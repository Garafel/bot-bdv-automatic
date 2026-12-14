// ============================================================================
// BDV Auto — HOST MANAGER
// ----------------------------------------------------------------------------
// - Sin dependencias externas: solo Node.js >= 18.
// - Endpoints de la app: /health, /api/device/check, /api/status,
//   /api/primer-paso, /api/compra, /api/logs, /api/bcv,
//   /api/update/check, /api/update/download
// - Panel de manager: / (protegido por contrasena, ver MANAGER_PASSWORD)
// - Persistencia: Upstash Redis (REST) con respaldo local en data/state.json
// ============================================================================

'use strict';

const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const PORT = process.env.PORT || 3000;
const MANAGER_PASSWORD = process.env.MANAGER_PASSWORD || 'bdv-manager-2026';
const AUTO_APPROVE = (process.env.AUTO_APPROVE || 'true') === 'true';
const TOKEN_TTL_MS = 12 * 60 * 60 * 1000;

const DATA_DIR = path.join(__dirname, 'data');
const APK_DIR = path.join(__dirname, 'apk');
const STATE_FILE = path.join(DATA_DIR, 'state.json');
const APK_META_FILE = path.join(APK_DIR, 'meta.json');
const PANEL_FILE = path.join(__dirname, 'public', 'index.html');

const MAX_DEVICES = 500;
const MAX_DEVICE_ID_LEN = 120;
const MAX_EVENTOS = 150;
const MAX_COMPRAS = 250;
const MAX_LOGS_POR_DISPOSITIVO = 80;
const BCV_CACHE_MS = 15 * 60 * 1000;
const HEARTBEAT_MS = 3 * 60 * 1000;

const LOGIN_WINDOW_MS = 15 * 60 * 1000;
const LOGIN_MAX_INTENTOS = 10;

const BCV_ENDPOINTS = {
  dolares_oficial: 'https://ve.dolarapi.com/v1/dolares/oficial',
  dolares_ultimo: 'https://ve.dolarapi.com/v1/dolares/oficial/ultimo',
  euros_oficial: 'https://ve.dolarapi.com/v1/euros/oficial',
  euros_ultimo: 'https://ve.dolarapi.com/v1/euros/oficial/ultimo',
};

// ---------------------------------------------------------------------------
// Estado
// ---------------------------------------------------------------------------
let state = {
  devices: {},
  eventos: [],
  compras: [],
  compraStats: { ok: 0, fail: 0, totalUsd: 0 },
  manualRate: 0,
  bcvSource: 'dolares_oficial',
  bcv: { rate: 0, ts: 0, fechaActualizacion: '', source: 'dolares_oficial' },
};

function limpiarDeviceId(raw) {
  const id = String(raw || '').trim();
  if (!id || id.length > MAX_DEVICE_ID_LEN) return '';
  return id;
}

function parseModelo(id) {
  const m = /^(\S.*?)\s*\[([^\]]*)\]$/.exec(String(id || '').trim());
  if (m) return { modelo: m[1].trim(), androidId: m[2].trim() };
  return { modelo: String(id || '').trim(), androidId: '' };
}

function nuevoDispositivo(id) {
  const info = parseModelo(id);
  return {
    id,
    modelo: info.modelo,
    androidId: info.androidId,
    alias: '',
    notes: '',
    expiresAt: 0,
    allowed: AUTO_APPROVE,
    reason: '',
    firstSeen: Date.now(),
    lastSeen: 0,
    lastStatus: null,
    lastCompra: null,
    lastPrimerPaso: null,
    stats: { ok: 0, fail: 0, totalUsd: 0 },
    appVersion: '',
    appVersionCode: 0,
    pendingCommand: null,
    lastCommandId: '',
    lastCommandAt: 0,
    logs: [],
  };
}

function estaVencido(dev, ahora = Date.now()) {
  return !!(dev && Number(dev.expiresAt) > 0 && ahora > Number(dev.expiresAt));
}

function esCompraExitosa(status) {
  const s = String(status || '').toLowerCase().trim();
  if (!s) return false;
  if (/(error|fall|fail|rechaz|cancel|deneg|insufic|timeout|sin saldo|bloque)/.test(s)) return false;
  return /(ok|exit|exito|success|complet|aprobad|comprad|realizad)/.test(s);
}

function nombreVisible(dev) {
  if (!dev) return '';
  return dev.alias ? `${dev.alias} (${dev.modelo || dev.id})` : (dev.modelo || dev.id);
}

function getDevice(rawId, crear) {
  const id = limpiarDeviceId(rawId);
  if (!id) return null;
  if (!state.devices[id] && crear) {
    if (Object.keys(state.devices).length >= MAX_DEVICES) return null;
    state.devices[id] = nuevoDispositivo(id);
    agregarEvento('dispositivo', id, { info: 'Dispositivo registrado' });
  }
  return state.devices[id] || null;
}

function normalizarDispositivos() {
  if (!Array.isArray(state.eventos)) state.eventos = [];
  if (!Array.isArray(state.compras)) state.compras = [];
  if (!state.compraStats || typeof state.compraStats !== 'object') {
    state.compraStats = { ok: 0, fail: 0, totalUsd: 0 };
  }
  if (!state.devices || typeof state.devices !== 'object') state.devices = {};
  if (!BCV_ENDPOINTS[state.bcvSource]) state.bcvSource = 'dolares_oficial';
  if (!state.bcv || typeof state.bcv !== 'object') {
    state.bcv = { rate: 0, ts: 0, fechaActualizacion: '', source: state.bcvSource };
  } else {
    if (state.bcv.fechaActualizacion === undefined) state.bcv.fechaActualizacion = '';
    if (!BCV_ENDPOINTS[state.bcv.source]) state.bcv.source = state.bcvSource;
  }

  for (const id of Object.keys(state.devices)) {
    if (!id.trim()) {
      delete state.devices[id];
      continue;
    }
    const d = state.devices[id];
    if (d.modelo === undefined) {
      const info = parseModelo(id);
      d.modelo = info.modelo;
      d.androidId = info.androidId;
    }
    if (d.alias === undefined) d.alias = '';
    if (d.notes === undefined) d.notes = '';
    if (d.expiresAt === undefined) d.expiresAt = 0;
    if (!d.stats || typeof d.stats !== 'object') d.stats = { ok: 0, fail: 0, totalUsd: 0 };
    if (!Array.isArray(d.logs)) d.logs = [];
  }
}

function agregarEvento(tipo, deviceId, data) {
  state.eventos.unshift({ ts: Date.now(), tipo, deviceId, data });
  if (state.eventos.length > MAX_EVENTOS) state.eventos.length = MAX_EVENTOS;
  programarGuardado(true);
}

// ---------------------------------------------------------------------------
// Persistencia (Upstash Redis + respaldo local)
// ---------------------------------------------------------------------------
const UPSTASH_URL = (process.env.UPSTASH_REDIS_REST_URL || '').replace(/\/+$/, '');
const UPSTASH_TOKEN = process.env.UPSTASH_REDIS_REST_TOKEN || '';
const STATE_KEY = 'bdv_auto_state';
const UPSTASH_THROTTLE_MS = 60 * 1000;

async function upstashCmd(comando) {
  if (!UPSTASH_URL || !UPSTASH_TOKEN) return null;
  const ctl = new AbortController();
  const t = setTimeout(() => ctl.abort(), 8000);
  try {
    const res = await fetch(UPSTASH_URL, {
      method: 'POST',
      headers: {
        Authorization: `Bearer ${UPSTASH_TOKEN}`,
        'Content-Type': 'application/json',
      },
      body: JSON.stringify(comando),
      signal: ctl.signal,
    });
    if (!res.ok) throw new Error('Upstash HTTP ' + res.status);
    const j = await res.json();
    return j.result;
  } finally {
    clearTimeout(t);
  }
}

let saveTimer = null;
let saveIsUrgent = false;
let lastUpstashSave = 0;

async function guardarAhora() {
  if (saveTimer) {
    clearTimeout(saveTimer);
    saveTimer = null;
  }
  saveIsUrgent = false;
  const payload = JSON.stringify(state);

  if (UPSTASH_URL && UPSTASH_TOKEN) {
    try {
      await upstashCmd(['SET', STATE_KEY, payload]);
      lastUpstashSave = Date.now();
    } catch (e) {
      console.error('Error guardando en Upstash:', e.message);
    }
  }

  try {
    fs.mkdirSync(DATA_DIR, { recursive: true });
    fs.writeFileSync(STATE_FILE, payload);
  } catch (e) {
    console.error('No se pudo guardar el estado local:', e.message);
  }
}

function programarGuardado(urgente = false) {
  if (urgente) {
    if (saveTimer && !saveIsUrgent) {
      clearTimeout(saveTimer);
      saveTimer = null;
    }
    if (saveTimer) return;
    saveIsUrgent = true;
    saveTimer = setTimeout(() => { guardarAhora(); }, 1500);
    return;
  }

  if (saveTimer) return;
  const espera = (UPSTASH_URL && UPSTASH_TOKEN)
    ? Math.max(1500, UPSTASH_THROTTLE_MS - (Date.now() - lastUpstashSave))
    : 3000;
  saveIsUrgent = false;
  saveTimer = setTimeout(() => { guardarAhora(); }, espera);
}

async function cargarEstado() {
  if (UPSTASH_URL && UPSTASH_TOKEN) {
    try {
      const raw = await upstashCmd(['GET', STATE_KEY]);
      if (raw) {
        state = Object.assign(state, JSON.parse(raw));
        console.log('Estado restaurado desde Upstash Redis');
      }
    } catch (e) {
      console.error('No se pudo cargar desde Upstash:', e.message);
    }
  } else {
    try {
      if (fs.existsSync(STATE_FILE)) {
        state = Object.assign(state, JSON.parse(fs.readFileSync(STATE_FILE, 'utf8')));
        console.log('Estado restaurado desde', STATE_FILE);
      }
    } catch (e) {
      console.error('No se pudo cargar el estado local, se inicia limpio:', e.message);
    }
  }
  try { fs.mkdirSync(APK_DIR, { recursive: true }); } catch (_) {}
  normalizarDispositivos();
}

function leerMetaApk() {
  try {
    if (fs.existsSync(APK_META_FILE)) {
      const meta = JSON.parse(fs.readFileSync(APK_META_FILE, 'utf8'));
      const ruta = path.join(APK_DIR, path.basename(meta.filename || ''));
      if (meta.filename && fs.existsSync(ruta)) return meta;
    }
  } catch (_) {}
  return null;
}

// ---------------------------------------------------------------------------
// Tasa BCV (DolarApi Venezuela con cache; prioridad a la manual)
// ---------------------------------------------------------------------------
async function consultarBcvApi(forzar = false) {
  const source = BCV_ENDPOINTS[state.bcvSource] ? state.bcvSource : 'dolares_oficial';
  const ahora = Date.now();
  if (
    !forzar &&
    state.bcv.rate > 0 &&
    state.bcv.source === source &&
    (ahora - state.bcv.ts) < BCV_CACHE_MS
  ) {
    return state.bcv.rate;
  }

  try {
    const ctl = new AbortController();
    const t = setTimeout(() => ctl.abort(), 8000);
    const res = await fetch(BCV_ENDPOINTS[source], {
      headers: { Accept: 'application/json' },
      signal: ctl.signal,
    });
    clearTimeout(t);
    if (res.ok) {
      const j = await res.json();
      const valor = Number(j && (j.promedio || j.venta || j.compra)) || 0;
      if (valor > 0) {
        state.bcv = {
          rate: valor,
          ts: ahora,
          source,
          fechaActualizacion: String(j.fechaActualizacion || ''),
        };
        programarGuardado(forzar);
        return valor;
      }
    }
  } catch (e) {
    console.error('Error consultando DolarApi:', e.message);
  }
  return state.bcv.rate || 0;
}

async function obtenerTasaBcv() {
  if (state.manualRate > 0) return state.manualRate;
  return consultarBcvApi(false);
}

// ---------------------------------------------------------------------------
// Sesiones y seguridad del panel
// ---------------------------------------------------------------------------
const tokens = new Map();
const loginIntentos = new Map();

function obtenerIp(req) {
  const fwd = req.headers['x-forwarded-for'];
  if (typeof fwd === 'string' && fwd.trim()) return fwd.split(',')[0].trim();
  return req.socket.remoteAddress || 'unknown';
}

function passwordValida(input) {
  if (typeof input !== 'string') return false;
  const hashInput = crypto.createHash('sha256').update(input).digest();
  const hashActual = crypto.createHash('sha256').update(MANAGER_PASSWORD).digest();
  return crypto.timingSafeEqual(hashInput, hashActual);
}

function estaBloqueadoLogin(ip) {
  const ahora = Date.now();
  const reg = loginIntentos.get(ip);
  if (!reg) return false;
  if (ahora > reg.resetAt) {
    loginIntentos.delete(ip);
    return false;
  }
  return reg.count >= LOGIN_MAX_INTENTOS;
}

function registrarFalloLogin(ip) {
  const ahora = Date.now();
  const reg = loginIntentos.get(ip);
  if (!reg || ahora > reg.resetAt) {
    loginIntentos.set(ip, { count: 1, resetAt: ahora + LOGIN_WINDOW_MS });
  } else {
    reg.count += 1;
  }
}

function limpiarTokensExpirados() {
  const ahora = Date.now();
  for (const [tok, exp] of tokens.entries()) {
    if (exp < ahora) tokens.delete(tok);
  }
  for (const [ip, reg] of loginIntentos.entries()) {
    if (ahora > reg.resetAt) loginIntentos.delete(ip);
  }
}

function nuevoToken() {
  limpiarTokensExpirados();
  const tok = crypto.randomBytes(24).toString('hex');
  tokens.set(tok, Date.now() + TOKEN_TTL_MS);
  return tok;
}

function tokenValido(req) {
  const h = req.headers['authorization'] || '';
  const m = h.match(/^Bearer ([a-f0-9]+)$/i);
  if (!m) return false;
  const exp = tokens.get(m[1]);
  if (!exp || exp < Date.now()) {
    tokens.delete(m[1]);
    return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Utilidades HTTP
// ---------------------------------------------------------------------------
function leerJson(req, limite) {
  return new Promise((resolve) => {
    let bufs = [];
    let total = 0;
    req.on('data', (c) => {
      total += c.length;
      if (total > limite) { req.destroy(); resolve(null); return; }
      bufs.push(c);
    });
    req.on('end', () => {
      try { resolve(JSON.parse(Buffer.concat(bufs).toString('utf8') || '{}')); }
      catch (_) { resolve(null); }
    });
    req.on('error', () => resolve(null));
  });
}

function leerBinario(req, limite) {
  return new Promise((resolve) => {
    let bufs = [];
    let total = 0;
    req.on('data', (c) => {
      total += c.length;
      if (total > limite) { req.destroy(); resolve(null); return; }
      bufs.push(c);
    });
    req.on('end', () => resolve(Buffer.concat(bufs)));
    req.on('error', () => resolve(null));
  });
}

function enviarJson(res, codigo, obj) {
  const cuerpo = JSON.stringify(obj);
  res.writeHead(codigo, {
    'Content-Type': 'application/json; charset=utf-8',
    'Cache-Control': 'no-store',
  });
  res.end(cuerpo);
}

function agregarLog(device, lineas) {
  if (!device) return;
  const arr = Array.isArray(lineas) ? lineas : [lineas];
  for (const l of arr.slice(-50)) {
    device.logs.push(`[${new Date().toISOString()}] ${String(l)}`);
  }
  if (device.logs.length > MAX_LOGS_POR_DISPOSITIVO) {
    device.logs = device.logs.slice(-MAX_LOGS_POR_DISPOSITIVO);
  }
  programarGuardado(false);
}

// ---------------------------------------------------------------------------
// Servidor
// ---------------------------------------------------------------------------
const server = http.createServer(async (req, res) => {
  const u = new URL(req.url, 'http://x');
  const ruta = u.pathname;

  try {
    // ----------------------- Endpoints de la APP ---------------------------
    if (req.method === 'GET' && ruta === '/health') {
      return enviarJson(res, 200, { status: 'ok', ts: Date.now() });
    }

    if (req.method === 'GET' && ruta === '/api/device/check') {
      const deviceId = limpiarDeviceId(u.searchParams.get('deviceId'));
      const appVersion = String(u.searchParams.get('appVersion') || '').slice(0, 32);
      const appVersionCode = parseInt(u.searchParams.get('appVersionCode') || '0', 10) || 0;
      if (!deviceId) return enviarJson(res, 200, { allowed: false, reason: 'deviceId faltante o invalido' });

      const dev = getDevice(deviceId, true);
      if (!dev) return enviarJson(res, 429, { allowed: false, reason: 'Limite de dispositivos alcanzado' });

      dev.lastSeen = Date.now();
      if (appVersion) dev.appVersion = appVersion;
      if (appVersionCode) dev.appVersionCode = appVersionCode;
      programarGuardado(false);

      const vencido = estaVencido(dev);
      const permitido = !!dev.allowed && !vencido;
      const motivo = !dev.allowed
        ? (dev.reason || 'Acceso revocado por el administrador')
        : (vencido ? 'Licencia vencida. Contacta al administrador para renovar.' : '');

      const respuesta = { allowed: permitido, reason: motivo };
      if (permitido && dev.pendingCommand) {
        const cmd = dev.pendingCommand;
        dev.pendingCommand = null;
        dev.lastCommandId = cmd.commandId;
        dev.lastCommandAt = Date.now();
        agregarEvento('comando', deviceId, {
          command: cmd.command,
          monto: cmd.monto,
          commandId: cmd.commandId,
          info: 'Entregado al dispositivo',
        });
        respuesta.command = cmd.command;
        respuesta.monto = cmd.monto || 0;
        respuesta.commandId = cmd.commandId;
      }
      return enviarJson(res, 200, respuesta);
    }

    if (req.method === 'POST' && ruta === '/api/status') {
      const j = (await leerJson(req, 64 * 1024)) || {};
      const deviceId = limpiarDeviceId(j.deviceId);
      if (!deviceId) return enviarJson(res, 400, { error: 'deviceId faltante o invalido' });

      const dev = getDevice(deviceId, true);
      if (!dev) return enviarJson(res, 429, { error: 'Limite de dispositivos alcanzado' });

      dev.lastSeen = Date.now();
      dev.lastStatus = {
        ts: Date.now(),
        screen: String(j.screen || ''),
        monto: Number(j.monto) || 0,
        running: !!j.running,
        details: String(j.details || ''),
      };
      if (j.appVersion) dev.appVersion = String(j.appVersion).slice(0, 32);
      if (j.appVersionCode) dev.appVersionCode = parseInt(j.appVersionCode, 10) || 0;
      programarGuardado(false);
      return enviarJson(res, 200, { ok: true });
    }

    if (req.method === 'POST' && ruta === '/api/primer-paso') {
      const j = (await leerJson(req, 64 * 1024)) || {};
      const deviceId = limpiarDeviceId(j.deviceId);
      if (!deviceId) return enviarJson(res, 400, { error: 'deviceId faltante o invalido' });

      const dev = getDevice(deviceId, true);
      if (!dev) return enviarJson(res, 429, { error: 'Limite de dispositivos alcanzado' });

      dev.lastSeen = Date.now();
      dev.lastPrimerPaso = { ts: Date.now(), monto: Number(j.monto) || 0, details: String(j.details || '') };
      agregarEvento('primer-paso', deviceId, { monto: Number(j.monto) || 0, details: String(j.details || '') });
      return enviarJson(res, 200, { ok: true });
    }

    if (req.method === 'POST' && ruta === '/api/compra') {
      const j = (await leerJson(req, 64 * 1024)) || {};
      const deviceId = limpiarDeviceId(j.deviceId);
      if (!deviceId) return enviarJson(res, 400, { error: 'deviceId faltante o invalido' });

      const dev = getDevice(deviceId, true);
      if (!dev) return enviarJson(res, 429, { error: 'Limite de dispositivos alcanzado' });

      const ahora = Date.now();
      const status = String(j.status || '');
      const monto = Number(j.monto) || 0;
      const tasa = String(j.tasa || '');
      const operacion = String(j.operacion || '');
      const detalles = String(j.detalles || '');
      const ok = esCompraExitosa(status);

      dev.lastSeen = ahora;
      dev.lastCompra = { ts: ahora, status, monto, tasa, operacion, detalles, ok };
      if (!dev.stats) dev.stats = { ok: 0, fail: 0, totalUsd: 0 };
      if (ok) {
        dev.stats.ok += 1;
        dev.stats.totalUsd = Math.round((dev.stats.totalUsd + monto) * 100) / 100;
        state.compraStats.ok += 1;
        state.compraStats.totalUsd = Math.round((state.compraStats.totalUsd + monto) * 100) / 100;
      } else {
        dev.stats.fail += 1;
        state.compraStats.fail += 1;
      }

      state.compras.unshift({
        ts: ahora,
        deviceId,
        alias: dev.alias || '',
        modelo: dev.modelo || deviceId,
        status,
        monto,
        tasa,
        operacion,
        detalles,
        ok,
      });
      if (state.compras.length > MAX_COMPRAS) state.compras.length = MAX_COMPRAS;

      agregarEvento('compra', deviceId, { status, monto, tasa, operacion, detalles, ok });
      return enviarJson(res, 200, { ok: true });
    }

    if (req.method === 'POST' && ruta === '/api/logs') {
      const j = (await leerJson(req, 512 * 1024)) || {};
      const deviceId = limpiarDeviceId(j.deviceId);
      if (!deviceId) return enviarJson(res, 400, { error: 'deviceId faltante o invalido' });

      const dev = state.devices[deviceId];
      if (dev) agregarLog(dev, j.lines || []);
      return enviarJson(res, 200, { ok: true });
    }

    if (req.method === 'GET' && ruta === '/api/bcv') {
      const tasa = await obtenerTasaBcv();
      return enviarJson(res, 200, { tasa });
    }

    if (req.method === 'GET' && ruta === '/api/update/check') {
      const meta = leerMetaApk();
      const versionCode = parseInt(u.searchParams.get('versionCode') || '0', 10) || 0;
      if (meta && meta.versionCode > versionCode) {
        return enviarJson(res, 200, {
          hasUpdate: true,
          latestVersionCode: meta.versionCode,
          latestVersionName: meta.versionName || '',
          downloadUrl: '/api/update/download',
          changelog: meta.changelog || '',
        });
      }
      return enviarJson(res, 200, {
        hasUpdate: false,
        latestVersionCode:
