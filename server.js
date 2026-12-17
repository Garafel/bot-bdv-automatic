// ============================================================================
// BDV Auto — HOST MANAGER
// ----------------------------------------------------------------------------
// - Sin dependencias externas: solo Node.js >= 18.
// - Endpoints de la app: /health, /api/device/check, /api/status,
//   /api/primer-paso, /api/compra, /api/logs, /api/bcv,
//   /api/update/check, /api/update/download
// - Soporta dos apps aisladas en el mismo celular: BOT ('bot') y BDV Mod ('bdv')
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
const MAX_FOLDERS = 50;
const MAX_DEVICE_ID_LEN = 140;
const MAX_EVENTOS = 150;
const MAX_COMPRAS = 250;
const MAX_LOGS_POR_DISPOSITIVO = 80;
const BCV_CACHE_MS = 15 * 60 * 1000;
const HEARTBEAT_MS = 3 * 60 * 1000;

const LOGIN_WINDOW_MS = 15 * 60 * 1000;
const LOGIN_MAX_INTENTOS = 10;

const BDV_PREFIX = 'bdv::';
const FOLDER_COLORS = ['blue', 'green', 'amber', 'red', 'purple', 'cyan', 'pink', 'slate'];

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
  folders: [],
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

function quitarPrefijoBdv(id) {
  const s = String(id || '').trim();
  return s.startsWith(BDV_PREFIX) ? s.slice(BDV_PREFIX.length) : s;
}

function parseModelo(id) {
  const limpio = quitarPrefijoBdv(id);
  const m = /^(\S.*?)\s*\[([^\]]*)\]$/.exec(limpio);
  if (m) return { modelo: m[1].trim(), androidId: m[2].trim() };
  return { modelo: limpio, androidId: '' };
}

function detectarAppType(hint) {
  if (!hint || typeof hint !== 'object') return 'bot';
  if (hint.appType === 'bdv' || hint.appType === 'bot') return hint.appType;
  const ver = String(hint.appVersion || '');
  const scr = String(hint.screen || '');
  const det = String(hint.details || '');
  if (/bdv_?mod|bdv_?app|bdv_?digital/i.test(ver)) return 'bdv';
  if (/^bdv_/i.test(scr)) return 'bdv';
  if (/huella\s*autom/i.test(det)) return 'bdv';
  if (Array.isArray(hint.lines)) {
    const sample = hint.lines.slice(-10).join('\n');
    if (/bdv_?mod|bdv_?app_abierta|huella\s*autom/i.test(sample)) return 'bdv';
  }
  return 'bot';
}

function resolverClaveDispositivo(rawId, hint = {}) {
  const limpio = limpiarDeviceId(rawId);
  if (!limpio) return { key: '', rawDeviceId: '', appType: 'bot' };
  if (limpio.startsWith(BDV_PREFIX)) {
    return { key: limpio, rawDeviceId: limpio.slice(BDV_PREFIX.length), appType: 'bdv' };
  }

  const detectado = detectarAppType(hint);
  if (detectado === 'bdv') {
    return { key: BDV_PREFIX + limpio, rawDeviceId: limpio, appType: 'bdv' };
  }

  const tienePistaBot = !!(
    String(hint.appVersion || '').trim() ||
    String(hint.screen || '').trim() ||
    String(hint.details || '').trim()
  );

  // Si un endpoint llega sin version ni pantalla (ej. /api/logs) y solo existe ficha BDV
  if (!tienePistaBot && state.devices[BDV_PREFIX + limpio] && !state.devices[limpio]) {
    return { key: BDV_PREFIX + limpio, rawDeviceId: limpio, appType: 'bdv' };
  }

  return { key: limpio, rawDeviceId: limpio, appType: 'bot' };
}

function nuevoDispositivo(key, rawDeviceId, appType) {
  const info = parseModelo(rawDeviceId || key);
  return {
    id: key,
    rawDeviceId: rawDeviceId || quitarPrefijoBdv(key),
    appType: appType === 'bdv' ? 'bdv' : 'bot',
    modelo: info.modelo,
    androidId: info.androidId,
    alias: '',
    notes: '',
    folderId: '',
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
  return dev.alias ? `${dev.alias} (${dev.modelo || dev.rawDeviceId || dev.id})` : (dev.modelo || dev.rawDeviceId || dev.id);
}

function getFolderById(folderId) {
  if (!folderId) return null;
  return state.folders.find((f) => f.id === folderId) || null;
}

function getDevice(rawId, crear, hint = {}) {
  const { key, rawDeviceId, appType } = resolverClaveDispositivo(rawId, hint);
  if (!key) return null;
  if (!state.devices[key] && crear) {
    if (Object.keys(state.devices).length >= MAX_DEVICES) return null;
    state.devices[key] = nuevoDispositivo(key, rawDeviceId, appType);
    agregarEvento(
      'dispositivo',
      key,
      { info: appType === 'bdv' ? 'Dispositivo BDV Mod registrado' : 'Dispositivo Bot registrado' },
      appType
    );
  }
  return state.devices[key] || null;
}

function normalizarDispositivos() {
  if (!Array.isArray(state.eventos)) state.eventos = [];
  if (!Array.isArray(state.compras)) state.compras = [];
  if (!Array.isArray(state.folders)) state.folders = [];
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

  const seenFolderIds = new Set();
  state.folders = state.folders
    .filter((f) => f && typeof f === 'object' && String(f.id || '').trim() && String(f.name || '').trim())
    .slice(0, MAX_FOLDERS)
    .map((f) => ({
      id: String(f.id).trim().slice(0, 40),
      name: String(f.name).trim().slice(0, 40),
      color: FOLDER_COLORS.includes(f.color) ? f.color : 'blue',
      createdAt: Number(f.createdAt) || Date.now(),
    }))
    .filter((f) => {
      if (seenFolderIds.has(f.id)) return false;
      seenFolderIds.add(f.id);
      return true;
    });

  let huboMigracion = false;
  for (const id of Object.keys(state.devices)) {
    if (!id.trim()) {
      delete state.devices[id];
      continue;
    }
    const d = state.devices[id];
    const esClaveBdv = id.startsWith(BDV_PREFIX);
    const tipoDetectado = esClaveBdv
      ? 'bdv'
      : detectarAppType({
          appType: d.appType,
          appVersion: d.appVersion,
          screen: d.lastStatus && d.lastStatus.screen,
          details: d.lastStatus && d.lastStatus.details,
        });

    let targetKey = id;
    if (tipoDetectado === 'bdv' && !esClaveBdv) {
      const nuevaClave = BDV_PREFIX + id;
      if (!state.devices[nuevaClave]) {
        state.devices[nuevaClave] = d;
        delete state.devices[id];
        targetKey = nuevaClave;
        huboMigracion = true;
      }
    }

    const dev = state.devices[targetKey];
    dev.id = targetKey;
    dev.appType = tipoDetectado;
    dev.rawDeviceId = quitarPrefijoBdv(targetKey);
    const info = parseModelo(dev.rawDeviceId);
    if (!dev.modelo || dev.modelo.startsWith(BDV_PREFIX)) dev.modelo = info.modelo;
    if (dev.androidId === undefined) dev.androidId = info.androidId;
    if (dev.alias === undefined) dev.alias = '';
    if (dev.notes === undefined) dev.notes = '';
    if (dev.expiresAt === undefined) dev.expiresAt = 0;
    if (!dev.folderId || !seenFolderIds.has(dev.folderId)) dev.folderId = '';
    if (!dev.stats || typeof dev.stats !== 'object') dev.stats = { ok: 0, fail: 0, totalUsd: 0 };
    if (!Array.isArray(dev.logs)) dev.logs = [];
    if (dev.appType === 'bdv') dev.pendingCommand = null;
  }

  for (const ev of state.eventos) {
    if (!ev.appType) {
      const dev = state.devices[ev.deviceId] || state.devices[BDV_PREFIX + ev.deviceId];
      ev.appType = dev ? dev.appType : (ev.tipo === 'sistema' ? 'sistema' : 'bot');
    }
  }

  if (huboMigracion) programarGuardado(true);
}

function agregarEvento(tipo, deviceId, data, appTypeOverride) {
  const dev = state.devices[deviceId];
  const appType = appTypeOverride || (dev ? dev.appType : (tipo === 'sistema' ? 'sistema' : 'bot'));
  state.eventos.unshift({ ts: Date.now(), tipo, deviceId, appType, data });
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
      const appParam = String(u.searchParams.get('appType') || '').toLowerCase();
      if (!deviceId) return enviarJson(res, 200, { allowed: false, reason: 'deviceId faltante o invalido' });

      const dev = getDevice(deviceId, true, { appVersion, appType: appParam });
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
      if (dev.appType === 'bot' && permitido && dev.pendingCommand) {
        const cmd = dev.pendingCommand;
        dev.pendingCommand = null;
        dev.lastCommandId = cmd.commandId;
        dev.lastCommandAt = Date.now();
        agregarEvento('comando', dev.id, {
          command: cmd.command,
          monto: cmd.monto,
          commandId: cmd.commandId,
          info: 'Entregado al dispositivo',
        }, 'bot');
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

      const dev = getDevice(deviceId, true, {
        appVersion: j.appVersion,
        appType: j.appType,
        screen: j.screen,
        details: j.details,
      });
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

      const dev = getDevice(deviceId, true, { appType: 'bot' });
      if (!dev) return enviarJson(res, 429, { error: 'Limite de dispositivos alcanzado' });

      dev.lastSeen = Date.now();
      dev.lastPrimerPaso = { ts: Date.now(), monto: Number(j.monto) || 0, details: String(j.details || '') };
      agregarEvento('primer-paso', dev.id, { monto: Number(j.monto) || 0, details: String(j.details || '') }, 'bot');
      return enviarJson(res, 200, { ok: true });
    }

    if (req.method === 'POST' && ruta === '/api/compra') {
      const j = (await leerJson(req, 64 * 1024)) || {};
      const deviceId = limpiarDeviceId(j.deviceId);
      if (!deviceId) return enviarJson(res, 400, { error: 'deviceId faltante o invalido' });

      const dev = getDevice(deviceId, true, { appType: 'bot' });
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
        deviceId: dev.id,
        alias: dev.alias || '',
        modelo: dev.modelo || dev.rawDeviceId,
        folderId: dev.folderId || '',
        status,
        monto,
        tasa,
        operacion,
        detalles,
        ok,
      });
      if (state.compras.length > MAX_COMPRAS) state.compras.length = MAX_COMPRAS;

      agregarEvento('compra', dev.id, { status, monto, tasa, operacion, detalles, ok }, 'bot');
      return enviarJson(res, 200, { ok: true });
    }

    if (req.method === 'POST' && ruta === '/api/logs') {
      const j = (await leerJson(req, 512 * 1024)) || {};
      const deviceId = limpiarDeviceId(j.deviceId);
      if (!deviceId) return enviarJson(res, 400, { error: 'deviceId faltante o invalido' });

      const lines = Array.isArray(j.lines) ? j.lines : (j.lines ? [j.lines] : []);
      const { key } = resolverClaveDispositivo(deviceId, {
        appVersion: j.appVersion,
        appType: j.appType,
        lines,
      });
      const dev = state.devices[key] || state.devices[deviceId] || state.devices[BDV_PREFIX + deviceId];
      if (dev) agregarLog(dev, lines);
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
        latestVersionCode: versionCode,
        latestVersionName: '',
        downloadUrl: '/api/update/download',
        changelog: '',
      });
    }

    if (req.method === 'GET' && ruta === '/api/update/download') {
      const meta = leerMetaApk();
      if (!meta) return enviarJson(res, 404, { error: 'No hay APK publicada' });
      const archivo = path.join(APK_DIR, path.basename(meta.filename));
      if (!fs.existsSync(archivo)) return enviarJson(res, 404, { error: 'Archivo APK no encontrado' });
      const stat = fs.statSync(archivo);
      res.writeHead(200, {
        'Content-Type': 'application/vnd.android.package-archive',
        'Content-Length': stat.size,
        'Content-Disposition': `attachment; filename="${path.basename(archivo)}"`,
      });
      fs.createReadStream(archivo).pipe(res);
      return;
    }

    // ----------------------- Panel del MANAGER ----------------------------
    if (req.method === 'GET' && (ruta === '/' || ruta === '/index.html')) {
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
      let html;
      try {
        html = fs.readFileSync(PANEL_FILE);
      } catch (_) {
        html = Buffer.from(
          '<!DOCTYPE html><html lang="es"><head><meta charset="utf-8">' +
          '<meta name="viewport" content="width=device-width,initial-scale=1">' +
          '<title>BDV Auto — Manager</title><style>body{background:#0b1220;color:#e8eefc;' +
          "font-family:system-ui,sans-serif;padding:40px}h1{font-size:20px;margin-bottom:12px}" +
          'code{background:#18233a;padding:2px 6px;border-radius:6px}</style></head><body>' +
          '<h1>BDV Auto — Host Manager funcionando ✅</h1>' +
          '<p>El servidor esta activo, pero falta el panel completo: sube ' +
          '<code>public/index.html</code> al repositorio y vuelve a desplegar.</p></body></html>'
        );
      }
      return res.end(html);
    }

    if (req.method === 'POST' && ruta === '/panel/api/login') {
      const ip = obtenerIp(req);
      if (estaBloqueadoLogin(ip)) {
        return enviarJson(res, 429, { error: 'Demasiados intentos fallidos. Intenta nuevamente en 15 minutos.' });
      }
      const j = (await leerJson(req, 4096)) || {};
      if (j && passwordValida(j.password)) {
        loginIntentos.delete(ip);
        return enviarJson(res, 200, { token: nuevoToken() });
      }
      registrarFalloLogin(ip);
      return enviarJson(res, 401, { error: 'Contrasena incorrecta' });
    }

    if (ruta.startsWith('/panel/')) {
      if (!tokenValido(req)) return enviarJson(res, 401, { error: 'No autorizado' });

      if (req.method === 'GET' && ruta === '/panel/api/state') {
        const tasa = await obtenerTasaBcv();
        const ahora = Date.now();
        const dispositivos = {};
        for (const id of Object.keys(state.devices)) {
          const d = state.devices[id];
          const vencido = estaVencido(d, ahora);
          dispositivos[id] = Object.assign({}, d, {
            appType: d.appType === 'bdv' ? 'bdv' : 'bot',
            rawDeviceId: d.rawDeviceId || quitarPrefijoBdv(id),
            reportando: d.lastSeen > 0 && (ahora - d.lastSeen) < HEARTBEAT_MS,
            sinReporteMs: d.lastSeen > 0 ? Math.max(0, ahora - d.lastSeen) : 0,
            expired: vencido,
            effectiveAllowed: !!d.allowed && !vencido,
          });
        }
        return enviarJson(res, 200, {
          devices: dispositivos,
          folders: state.folders,
          heartbeatMs: HEARTBEAT_MS,
          eventos: state.eventos.slice(0, 120),
          compras: state.compras.slice(0, 200),
          compraStats: state.compraStats,
          manualRate: state.manualRate,
          bcv: tasa,
          bcvAutoRate: state.bcv.rate || 0,
          bcvAutoTs: state.bcv.ts || 0,
          bcvFecha: state.bcv.fechaActualizacion || '',
          bcvSource: state.bcvSource || 'dolares_oficial',
          apk: leerMetaApk(),
          autoApprove: AUTO_APPROVE,
        });
      }

      if (req.method === 'POST' && ruta === '/panel/api/folders') {
        const j = (await leerJson(req, 8192)) || {};
        const name = String(j.name || '').trim().slice(0, 40);
        const color = FOLDER_COLORS.includes(j.color) ? j.color : 'blue';
        if (!name) return enviarJson(res, 400, { error: 'El nombre de la carpeta es obligatorio' });

        const editId = String(j.id || '').trim();
        if (editId) {
          const folder = getFolderById(editId);
          if (!folder) return enviarJson(res, 404, { error: 'Carpeta no encontrada' });
          folder.name = name;
          folder.color = color;
          agregarEvento('sistema', '', { info: `Carpeta actualizada: ${name}` }, 'sistema');
          return enviarJson(res, 200, { ok: true, folder, folders: state.folders });
        }

        if (state.folders.length >= MAX_FOLDERS) {
          return enviarJson(res, 400, { error: `Limite maximo de ${MAX_FOLDERS} carpetas alcanzado` });
        }
        const folder = {
          id: 'f-' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6),
          name,
          color,
          createdAt: Date.now(),
        };
        state.folders.push(folder);
        agregarEvento('sistema', '', { info: `Carpeta creada: ${name}` }, 'sistema');
        return enviarJson(res, 200, { ok: true, folder, folders: state.folders });
      }

      if (req.method === 'POST' && ruta === '/panel/api/folders/delete') {
        const j = (await leerJson(req, 4096)) || {};
        const id = String(j.id || '').trim();
        const idx = state.folders.findIndex((f) => f.id === id);
        if (idx === -1) return enviarJson(res, 404, { error: 'Carpeta no encontrada' });

        const removed = state.folders.splice(idx, 1)[0];
        let moved = 0;
        for (const devId of Object.keys(state.devices)) {
          if (state.devices[devId].folderId === id) {
            state.devices[devId].folderId = '';
            moved += 1;
          }
        }
        agregarEvento('sistema', '', {
          info: `Carpeta eliminada: ${removed.name} (${moved} equipo(s) movidos a Sin carpeta)`,
        }, 'sistema');
        return enviarJson(res, 200, { ok: true, moved, folders: state.folders });
      }

      if (req.method === 'POST' && ruta === '/panel/api/command') {
        const j = (await leerJson(req, 8192)) || {};
        const dev = state.devices[limpiarDeviceId(j.deviceId)];
        const cmd = String(j.command || '').toUpperCase();
        if (!dev) return enviarJson(res, 404, { error: 'Dispositivo no encontrado' });
        if (dev.appType === 'bdv') {
          return enviarJson(res, 400, { error: 'BDV Mod no admite comandos remotos' });
        }
        if (!['START', 'STOP', 'WAKE', 'UPDATE'].includes(cmd)) {
          return enviarJson(res, 400, { error: 'Comando invalido (START, STOP, WAKE, UPDATE)' });
        }
        let monto = Number(j.monto) || 0;
        if (monto < 0) monto = 0;
        if (monto > 500) monto = 500;
        dev.pendingCommand = {
          command: cmd,
          monto,
          commandId: 'c-' + Date.now().toString(36) + Math.random().toString(36).slice(2, 7),
        };
        agregarEvento('comando', dev.id, {
          command: cmd,
          monto,
          commandId: dev.pendingCommand.commandId,
          info: 'Encolado por el manager',
        }, 'bot');
        return enviarJson(res, 200, { ok: true, entregara: 'en el siguiente poll del dispositivo (~4 s)' });
      }

      if (req.method === 'POST' && ruta === '/panel/api/command-all') {
        const j = (await leerJson(req, 8192)) || {};
        const cmd = String(j.command || '').toUpperCase();
        if (!['START', 'STOP', 'WAKE', 'UPDATE'].includes(cmd)) {
          return enviarJson(res, 400, { error: 'Comando invalido (START, STOP, WAKE, UPDATE)' });
        }
        let monto = Number(j.monto) || 0;
        if (monto < 0) monto = 0;
        if (monto > 500) monto = 500;
        const onlyOnline = j.onlyOnline !== false;
        const folderId = String(j.folderId || '').trim();
        const ahora = Date.now();
        let count = 0;
        let skipped = 0;

        for (const id of Object.keys(state.devices)) {
          const dev = state.devices[id];
          if (dev.appType !== 'bot') continue;
          if (folderId === '__none__' && dev.folderId) {
            skipped += 1;
            continue;
          }
          if (folderId && folderId !== '__none__' && dev.folderId !== folderId) {
            skipped += 1;
            continue;
          }
          const reportando = dev.lastSeen > 0 && (ahora - dev.lastSeen) < HEARTBEAT_MS;
          const permitido = !!dev.allowed && !estaVencido(dev, ahora);
          if (!permitido || (onlyOnline && !reportando)) {
            skipped += 1;
            continue;
          }
          dev.pendingCommand = {
            command: cmd,
            monto,
            commandId: 'cm-' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6),
          };
          count += 1;
        }

        if (count > 0) {
          const folderObj = folderId && folderId !== '__none__' ? getFolderById(folderId) : null;
          const scopeTxt = folderId === '__none__'
            ? ' [Sin carpeta]'
            : (folderObj ? ` [Carpeta: ${folderObj.name}]` : '');
          agregarEvento('comando', folderObj ? folderObj.name : 'TODOS', {
            command: cmd,
            monto,
            info: `Orden masiva encolada en ${count} bot(s)${scopeTxt}`,
          }, 'bot');
        }
        return enviarJson(res, 200, { ok: true, count, skipped });
      }

      if (req.method === 'POST' && ruta === '/panel/api/device/meta') {
        const j = (await leerJson(req, 16 * 1024)) || {};
        const dev = state.devices[limpiarDeviceId(j.deviceId)];
        if (!dev) return enviarJson(res, 404, { error: 'Dispositivo no encontrado' });

        if (j.alias !== undefined) dev.alias = String(j.alias || '').trim().slice(0, 80);
        if (j.notes !== undefined) dev.notes = String(j.notes || '').trim().slice(0, 400);
        if (j.folderId !== undefined) {
          const fid = String(j.folderId || '').trim();
          dev.folderId = fid && getFolderById(fid) ? fid : '';
        }
        if (j.expiresAt !== undefined) {
          const exp = Number(j.expiresAt);
          dev.expiresAt = isFinite(exp) && exp > 0 ? Math.floor(exp) : 0;
        }

        const folderObj = getFolderById(dev.folderId);
        const folderInfo = folderObj ? `carpeta: ${folderObj.name}` : 'sin carpeta';
        const licInfo = dev.expiresAt > 0
          ? `licencia hasta ${new Date(dev.expiresAt).toLocaleDateString('es-VE')}`
          : 'sin vencimiento';
        agregarEvento('dispositivo', dev.id, {
          info: `Ficha actualizada (${nombreVisible(dev)} · ${folderInfo} · ${licInfo})`,
        }, dev.appType);
        return enviarJson(res, 200, { ok: true });
      }

      if (req.method === 'POST' && ruta === '/panel/api/device/delete') {
        const j = (await leerJson(req, 8192)) || {};
        const id = limpiarDeviceId(j.deviceId);
        const dev = state.devices[id];
        if (!dev) return enviarJson(res, 404, { error: 'Dispositivo no encontrado' });
        const label = nombreVisible(dev);
        const appType = dev.appType;
        delete state.devices[id];
        agregarEvento('dispositivo', id, { info: `Dispositivo eliminado del panel (${label})` }, appType);
        return enviarJson(res, 200, { ok: true });
      }

      if (req.method === 'POST' && ruta === '/panel/api/allow') {
        const j = (await leerJson(req, 8192)) || {};
        const dev = state.devices[limpiarDeviceId(j.deviceId)];
        if (!dev) return enviarJson(res, 404, { error: 'Dispositivo no encontrado' });
        dev.allowed = !!j.allowed;
        dev.reason = dev.allowed ? '' : String(j.reason || 'Acceso revocado por el administrador');
        agregarEvento('dispositivo', dev.id, {
          info: dev.allowed ? 'Dispositivo PERMITIDO' : 'Dispositivo REVOCADO: ' + dev.reason,
        }, dev.appType);
        return enviarJson(res, 200, { ok: true });
      }

      if (req.method === 'POST' && ruta === '/panel/api/rate') {
        const j = (await leerJson(req, 4096)) || {};
        if (j.source && BCV_ENDPOINTS[j.source]) {
          state.bcvSource = j.source;
          await consultarBcvApi(true);
          agregarEvento('sistema', '', {
            info: `Fuente BCV cambiada a ${j.source} (${state.bcv.rate || 0})`,
          }, 'sistema');
          return enviarJson(res, 200, { ok: true, bcvSource: state.bcvSource, bcv: state.bcv });
        }
        if (j.refresh) {
          await consultarBcvApi(true);
          return enviarJson(res, 200, { ok: true, bcv: state.bcv });
        }
        let r = Number(j.rate);
        if (!isFinite(r) || r < 0) r = 0;
        state.manualRate = r > 0 ? r : 0;
        agregarEvento('sistema', '', {
          info: state.manualRate > 0 ? `Tasa BCV manual: ${state.manualRate}` : 'Tasa BCV manual desactivada (automatica)',
        }, 'sistema');
        return enviarJson(res, 200, { ok: true, manualRate: state.manualRate });
      }

      if (req.method === 'GET' && ruta === '/panel/api/logs') {
        const dev = state.devices[limpiarDeviceId(u.searchParams.get('deviceId'))];
        if (!dev) return enviarJson(res, 404, { error: 'Dispositivo no encontrado' });
        return enviarJson(res, 200, { logs: dev.logs.slice(-200) });
      }

      if (req.method === 'POST' && ruta === '/panel/api/apk') {
        const filename = String(req.headers['x-filename'] || 'BDV_AUTO.apk').replace(/[^\w.\-]/g, '_');
        const versionCode = parseInt(req.headers['x-version-code'] || '0', 10) || 0;
        const versionName = String(req.headers['x-version-name'] || '');
        const changelog = String(req.headers['x-changelog'] || '');
        if (!versionCode) return enviarJson(res, 400, { error: 'Falta X-Version-Code' });
        const cuerpo = await leerBinario(req, 100 * 1024 * 1024);
        if (!cuerpo || cuerpo.length < 1000) return enviarJson(res, 400, { error: 'APK vacia o muy pequena' });
        fs.mkdirSync(APK_DIR, { recursive: true });
        fs.writeFileSync(path.join(APK_DIR, filename), cuerpo);
        const meta = { filename, versionCode, versionName, changelog, uploadedAt: Date.now(), size: cuerpo.length };
        fs.writeFileSync(APK_META_FILE, JSON.stringify(meta, null, 2));
        agregarEvento('sistema', '', {
          info: `APK publicada: ${filename} v${versionName || versionCode} (${cuerpo.length} bytes)`,
        }, 'sistema');
        return enviarJson(res, 200, { ok: true, meta });
      }

      if (req.method === 'POST' && ruta === '/panel/api/apk/borrar') {
        try {
          const meta = leerMetaApk();
          if (meta) {
            const rutaApk = path.join(APK_DIR, path.basename(meta.filename));
            if (fs.existsSync(rutaApk)) fs.unlinkSync(rutaApk);
            if (fs.existsSync(APK_META_FILE)) fs.unlinkSync(APK_META_FILE);
          }
          agregarEvento('sistema', '', { info: 'APK OTA eliminada; la app ya no vera actualizaciones' }, 'sistema');
        } catch (e) { return enviarJson(res, 500, { error: e.message }); }
        return enviarJson(res, 200, { ok: true });
      }

      return enviarJson(res, 404, { error: 'Ruta de panel desconocida' });
    }

    return enviarJson(res, 404, { error: 'No encontrado' });
  } catch (e) {
    console.error('Error en', req.method, ruta, e);
    return enviarJson(res, 500, { error: 'Error interno' });
  }
});

async function apagarLimpio() {
  if (saveTimer) await guardarAhora();
  process.exit(0);
}
process.on('SIGTERM', apagarLimpio);
process.on('SIGINT', apagarLimpio);

cargarEstado().then(() => {
  server.listen(PORT, () => {
    console.log('BDV Auto — Host Manager escuchando en el puerto', PORT);
    console.log('Panel: http://localhost:' + PORT + '/');
    console.log(
      'Persistencia:',
      UPSTASH_URL && UPSTASH_TOKEN ? 'Upstash Redis (permanente)' : 'Local (efimera en Render Free)'
    );
    console.log(
      'Contrasena del manager:',
      MANAGER_PASSWORD === 'bdv-manager-2026'
        ? '(por defecto bdv-manager-2026, define MANAGER_PASSWORD para cambiarla)'
        : '(personalizada)'
    );
  });
});
