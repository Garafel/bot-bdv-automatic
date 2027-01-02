// ============================================================================
// BDV Auto — HOST MANAGER (Turso SQLite + Keep-Alive + 100+ dispositivos)
// ----------------------------------------------------------------------------
// - Sin dependencias externas: solo Node.js >= 18.
// - Endpoints de la app: /health, /api/device/check, /api/status,
//   /api/primer-paso, /api/compra, /api/logs, /api/bcv,
//   /api/update/check, /api/update/download
// - Soporta dos apps aisladas en el mismo celular: BOT ('bot') y BDV Mod ('bdv')
// - Keep-Alive integrado: auto-ping configurable guardado en Turso + monitor RAM
// ============================================================================

'use strict';

const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const zlib = require('zlib');

const PORT = process.env.PORT || 3000;
const MANAGER_PASSWORD = process.env.MANAGER_PASSWORD || 'bdv-manager-2026';
const MATRIX_PASSWORD = process.env.MATRIX_PASSWORD || 'Caribe123'; // clave de la Matriz (superadmin)
const AUTO_APPROVE = (process.env.AUTO_APPROVE || 'true') === 'true';
const TOKEN_TTL_MS = 12 * 60 * 60 * 1000;

const DATA_DIR = path.join(__dirname, 'data');
const APK_DIR = path.join(__dirname, 'apk');
const STATE_FILE = path.join(DATA_DIR, 'state.json');
const APK_META_FILE = path.join(APK_DIR, 'meta.json');
const PANEL_FILE = path.join(__dirname, 'public', 'index.html');

const MAX_DEVICES = 1000;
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
// Estado en memoria (RAM)
// ---------------------------------------------------------------------------
let state = {
  devices: {},
  admins: {},        // adminId -> {id, nombre, claveHash, activo, claveActiva, creadoEn, revocadoEn}
  invitaciones: {},  // code -> {code, adminId, usos, usados, creadoEn, expiraEn, revocada}
  folders: [],
  eventos: [],
  compras: [],
  compraStats: { ok: 0, fail: 0, totalUsd: 0 },
  manualRate: 0,
  bcvSource: 'dolares_oficial',
  bcv: { rate: 0, ts: 0, fechaActualizacion: '', source: 'dolares_oficial' },
  keepAlive: { enabled: false, intervalMin: 10, url: '' },
};

// Keep-Alive en RAM (no consume escrituras en Turso)
let detectedBaseUrl = String(process.env.RENDER_EXTERNAL_URL || '').replace(/\/+$/, '');
let kaTimer = null;
const keepAliveRuntime = {
  nextPingAt: 0,
  lastPingTs: 0,
  lastStatus: 0,
  lastLatencyMs: 0,
  lastError: '',
  okCount: 0,
  failCount: 0,
  history: [],
};

function limpiarUrlBase(raw) {
  const s = String(raw || '').trim().replace(/\/+$/, '');
  if (!s) return '';
  if (!/^https:\/\/[a-z0-9.-]+(:\d+)?(\/.*)?$/i.test(s)) return '';
  return s.replace(/\/health$/i, '');
}

function obtenerUrlKeepAlive() {
  const base = limpiarUrlBase(state.keepAlive && state.keepAlive.url)
    || limpiarUrlBase(detectedBaseUrl)
    || 'https://bdv-auto-manager.onrender.com';
  return base + '/health';
}

function registrarBaseDesdeReq(req) {
  if (detectedBaseUrl) return;
  const host = String(req.headers['x-forwarded-host'] || req.headers.host || '').split(',')[0].trim();
  if (!host || /^(localhost|127\.0\.0\.1)(:\d+)?$/i.test(host)) return;
  detectedBaseUrl = 'https://' + host;
}

function obtenerResumenKeepAlive() {
  const cfg = state.keepAlive || { enabled: false, intervalMin: 10, url: '' };
  const intervalMin = Math.max(1, Math.min(14, Number(cfg.intervalMin) || 10));
  return {
    enabled: !!cfg.enabled,
    intervalMin,
    url: cfg.url || '',
    targetUrl: obtenerUrlKeepAlive(),
    nextPingAt: cfg.enabled ? keepAliveRuntime.nextPingAt : 0,
    lastPingTs: keepAliveRuntime.lastPingTs,
    lastStatus: keepAliveRuntime.lastStatus,
    lastLatencyMs: keepAliveRuntime.lastLatencyMs,
    lastError: keepAliveRuntime.lastError,
    okCount: keepAliveRuntime.okCount,
    failCount: keepAliveRuntime.failCount,
    history: keepAliveRuntime.history.slice(0, 30),
  };
}

async function ejecutarKeepAlivePing(origen = 'server') {
  const targetUrl = obtenerUrlKeepAlive();
  const inicio = Date.now();
  const ctl = new AbortController();
  const t = setTimeout(() => ctl.abort(), 10000);
  let status = 0;
  let ok = false;
  let error = '';

  try {
    const res = await fetch(targetUrl, {
      method: 'GET',
      headers: { 'User-Agent': 'BDVAuto-KeepAlive/1.0', 'Cache-Control': 'no-cache' },
      signal: ctl.signal,
    });
    status = res.status;
    ok = res.ok;
    if (!ok) error = 'HTTP ' + status;
  } catch (e) {
    error = e && e.name === 'AbortError' ? 'Timeout (10 s)' : String((e && e.message) || 'Error de red');
  } finally {
    clearTimeout(t);
  }

  const ms = Math.max(1, Date.now() - inicio);
  keepAliveRuntime.lastPingTs = Date.now();
  keepAliveRuntime.lastStatus = status;
  keepAliveRuntime.lastLatencyMs = ms;
  keepAliveRuntime.lastError = error;
  if (ok) keepAliveRuntime.okCount += 1;
  else keepAliveRuntime.failCount += 1;

  keepAliveRuntime.history.unshift({
    ts: keepAliveRuntime.lastPingTs,
    source: origen,
    ok,
    status,
    ms,
    error,
  });
  if (keepAliveRuntime.history.length > 30) keepAliveRuntime.history.length = 30;
  return { ok, status, ms, error };
}

function reprogramarKeepAlive() {
  if (kaTimer) {
    clearInterval(kaTimer);
    kaTimer = null;
  }
  const cfg = state.keepAlive || { enabled: false, intervalMin: 10, url: '' };
  if (!cfg.enabled) {
    keepAliveRuntime.nextPingAt = 0;
    return;
  }
  const intervalMin = Math.max(1, Math.min(14, Number(cfg.intervalMin) || 10));
  const intervalMs = intervalMin * 60 * 1000;
  keepAliveRuntime.nextPingAt = Date.now() + intervalMs;

  kaTimer = setInterval(() => {
    keepAliveRuntime.nextPingAt = Date.now() + intervalMs;
    ejecutarKeepAlivePing('server').catch(() => {});
  }, intervalMs);
  if (kaTimer.unref) kaTimer.unref();
}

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

function serializarDispositivo(d) {
  const copia = Object.assign({}, d);
  delete copia.logs;
  return JSON.stringify(copia);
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

// ---------------------------------------------------------------------------
// Multi-admin: Matriz -> Admins -> Dispositivos (registro por invitacion)
// ---------------------------------------------------------------------------
function sha256hex(texto) {
   return crypto.createHash('sha256').update(String(texto || '')).digest('hex');
}

function clavesIguales(a, b) {
   const ha = crypto.createHash('sha256').update(String(a || '')).digest();
   const hb = crypto.createHash('sha256').update(String(b || '')).digest();
   try { return crypto.timingSafeEqual(ha, hb); } catch (_) { return false; }
}

function claveHashIguales(clavePlano, hashHex) {
   const h1 = crypto.createHash('sha256').update(String(clavePlano || '')).digest();
   const h2 = Buffer.from(String(hashHex || ''), 'hex');
   if (h2.length !== h1.length) return false;
   try { return crypto.timingSafeEqual(h1, h2); } catch (_) { return false; }
}

function nombreAdmin(adminId) {
   const a = state.admins && state.admins[adminId];
   return a ? a.nombre : 'admin';
}

function adminOk(adminId) {
   // Dispositivo sin admin asignado no depende de ningun admin (compatible con historico).
   if (!adminId) return true;
   const a = state.admins && state.admins[adminId];
   return !!(a && a.activo && a.claveActiva);
}

function fechaCaracas(ts) {
   try {
     return new Date(ts).toLocaleDateString('en-CA', { timeZone: 'America/Caracas' });
   } catch (_) {
     return new Date(ts).toISOString().slice(0, 10);
   }
}

// Resumen diario de sesiones por dispositivo (max 30 dias retenidos).
function registrarActividad(dev) {
   if (!dev) return;
   const ahora = Date.now();
   const hoy = fechaCaracas(ahora);
   if (!Array.isArray(dev.sesHist)) dev.sesHist = [];
   let s = dev.sesHist.length ? dev.sesHist[dev.sesHist.length - 1] : null;
   if (!s || s.fecha !== hoy) {
     while (dev.sesHist.length >= 30) dev.sesHist.shift();
     dev.sesHist.push({ fecha: hoy, primera: ahora, ultima: ahora, sesiones: 1 });
     marcarDispositivoSucio(dev.id, true);
   } else {
     if (ahora - Number(s.ultima || 0) > HEARTBEAT_MS) {
       s.sesiones = (Number(s.sesiones) || 1) + 1;
       marcarDispositivoSucio(dev.id, true);
     }
     s.ultima = ahora;
   }
}

function dispositivosDeAdmin(adminId) {
   return Object.values(state.devices).filter((d) => d.adminId === adminId);
}

function nombreVisible(dev) {
  if (!dev) return '';
  return dev.alias
    ? `${dev.alias} (${dev.modelo || dev.rawDeviceId || dev.id})`
    : (dev.modelo || dev.rawDeviceId || dev.id);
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
    marcarDispositivoSucio(key, true);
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
  if (!state.admins || typeof state.admins !== 'object') state.admins = {};
  if (!state.invitaciones || typeof state.invitaciones !== 'object') state.invitaciones = {};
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
  if (!state.keepAlive || typeof state.keepAlive !== 'object') {
    state.keepAlive = { enabled: false, intervalMin: 10, url: '' };
  } else {
    state.keepAlive.enabled = !!state.keepAlive.enabled;
    state.keepAlive.intervalMin = Math.max(1, Math.min(14, Number(state.keepAlive.intervalMin) || 10));
    state.keepAlive.url = limpiarUrlBase(state.keepAlive.url);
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

  let huboMigracionInterna = false;
  for (const admId of Object.keys(state.admins)) {
    const a = state.admins[admId];
    if (!a || typeof a !== 'object' || !String(a.id || '').trim()) { delete state.admins[admId]; continue; }
    a.id = String(a.id).trim();
    a.nombre = String(a.nombre || '').trim().slice(0, 40) || 'admin';
    a.claveHash = String(a.claveHash || '');
    a.activo = a.activo !== false;
    a.claveActiva = a.claveActiva !== false;
    a.creadoEn = Number(a.creadoEn) || Date.now();
    if (a.revocadoEn === undefined) a.revocadoEn = 0;
  }
  for (const code of Object.keys(state.invitaciones)) {
    const inv = state.invitaciones[code];
    if (!inv || typeof inv !== 'object' || !state.admins[inv.adminId]) { delete state.invitaciones[code]; continue; }
    inv.code = code;
    inv.usos = Math.max(1, Math.min(500, Number(inv.usos) || 5));
    inv.usados = Math.max(0, Number(inv.usados) || 0);
    inv.creadoEn = Number(inv.creadoEn) || Date.now();
    inv.expiraEn = Number(inv.expiraEn) || 0; // 0 = sin caducidad
    inv.revocada = !!inv.revocada;
  }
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
        huboMigracionInterna = true;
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
    if (dev.adminId === undefined) dev.adminId = '';
    if (!Array.isArray(dev.sesHist)) dev.sesHist = [];
    if (!Array.isArray(dev.logs)) dev.logs = [];
    if (dev.appType === 'bdv') dev.pendingCommand = null;
  }

  for (const ev of state.eventos) {
    if (!ev.appType) {
      const dev = state.devices[ev.deviceId] || state.devices[BDV_PREFIX + ev.deviceId];
      ev.appType = dev ? dev.appType : (ev.tipo === 'sistema' ? 'sistema' : 'bot');
    }
  }

  return huboMigracionInterna;
}

// ---------------------------------------------------------------------------
// Persistencia: Turso (principal) / Upstash Redis (migracion y respaldo) / Local
// ---------------------------------------------------------------------------
function normalizarTursoUrl(raw) {
  let s = String(raw || '').trim();
  if (!s) return '';
  s = s.replace(/^(libsql|turso):\/\//i, 'https://').replace(/\/+$/, '');
  if (!/\/v2\/pipeline$/i.test(s)) s += '/v2/pipeline';
  return s;
}

const TURSO_PIPELINE_URL = normalizarTursoUrl(process.env.TURSO_DATABASE_URL || '');
const TURSO_TOKEN = String(process.env.TURSO_AUTH_TOKEN || '').trim();
const USE_TURSO = !!(TURSO_PIPELINE_URL && TURSO_TOKEN);

const UPSTASH_URL = (process.env.UPSTASH_REDIS_REST_URL || '').replace(/\/+$/, '');
const UPSTASH_TOKEN = String(process.env.UPSTASH_REDIS_REST_TOKEN || '').trim();
const USE_UPSTASH = !!(UPSTASH_URL && UPSTASH_TOKEN);
const STATE_KEY = 'bdv_auto_state';

const HEARTBEAT_FLUSH_MS = 15 * 60 * 1000;
const UPSTASH_THROTTLE_MS = 60 * 1000;

function encodeTursoArg(v) {
  if (v === null || v === undefined) return { type: 'null' };
  if (typeof v === 'boolean') return { type: 'integer', value: v ? '1' : '0' };
  if (typeof v === 'number') {
    if (!Number.isFinite(v)) return { type: 'null' };
    if (Number.isInteger(v)) return { type: 'integer', value: String(v) };
    return { type: 'float', value: v };
  }
  if (typeof v === 'string') return { type: 'text', value: v };
  return { type: 'text', value: JSON.stringify(v) };
}

async function tursoPipeline(stmts) {
  if (!USE_TURSO || !stmts.length) return [];
  const requests = stmts.map((st) => {
    const stmt = { sql: st.sql };
    if (st.args && st.args.length) stmt.args = st.args.map(encodeTursoArg);
    return { type: 'execute', stmt };
  });
  requests.push({ type: 'close' });

  const ctl = new AbortController();
  const t = setTimeout(() => ctl.abort(), 12000);
  try {
    const res = await fetch(TURSO_PIPELINE_URL, {
      method: 'POST',
      headers: {
        Authorization: `Bearer ${TURSO_TOKEN}`,
        'Content-Type': 'application/json',
      },
      body: JSON.stringify({ requests }),
      signal: ctl.signal,
    });
    if (!res.ok) {
      const txt = await res.text().catch(() => '');
      throw new Error(`Turso HTTP ${res.status}: ${txt.slice(0, 180)}`);
    }
    const data = await res.json();
    const results = Array.isArray(data.results) ? data.results : [];
    const parsed = [];
    for (let i = 0; i < stmts.length; i++) {
      const r = results[i];
      if (!r || r.type === 'error') {
        throw new Error('Turso SQL error: ' + ((r && r.error && r.error.message) || 'desconocido'));
      }
      const execRes = r.response && r.response.result ? r.response.result : { cols: [], rows: [] };
      const cols = (execRes.cols || []).map((c) => c.name);
      const rows = (execRes.rows || []).map((row) => {
        const obj = {};
        for (let c = 0; c < cols.length; c++) {
          const cell = row[c];
          if (!cell || cell.type === 'null') obj[cols[c]] = null;
          else if (cell.type === 'integer') obj[cols[c]] = Number(cell.value);
          else if (cell.type === 'float') obj[cols[c]] = cell.value === null ? null : Number(cell.value);
          else obj[cols[c]] = cell.value;
        }
        return obj;
      });
      parsed.push({ cols, rows, affected: execRes.affected_row_count || 0 });
    }
    return parsed;
  } finally {
    clearTimeout(t);
  }
}

async function tursoBatchChunked(stmts, chunkSize = 40) {
  for (let i = 0; i < stmts.length; i += chunkSize) {
    await tursoPipeline(stmts.slice(i, i + chunkSize));
  }
}

async function upstashCmd(comando) {
  if (!USE_UPSTASH) return null;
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

const dirtyDevices = new Set();
const deletedDevices = new Set();
const heartbeatDevices = new Set();
const dirtyFolderIds = new Set();
const deletedFolderIds = new Set();
let pendingCompras = [];
let pendingEventos = [];
let dirtyConfig = false;
let trimCounter = 0;

let tursoReady = false;
let saveTimer = null;
let saveIsUrgent = false;
let flushing = false;
let lastUpstashSave = 0;

function marcarDispositivoSucio(id, urgente = true) {
  if (!id) return;
  deletedDevices.delete(id);
  if (urgente) {
    dirtyDevices.add(id);
    heartbeatDevices.delete(id);
    programarGuardado(true);
  } else if (!dirtyDevices.has(id)) {
    heartbeatDevices.add(id);
  }
}

function marcarDispositivoEliminado(id) {
  if (!id) return;
  dirtyDevices.delete(id);
  heartbeatDevices.delete(id);
  deletedDevices.add(id);
  programarGuardado(true);
}

function marcarCarpetaSucia(id) {
  if (!id) return;
  deletedFolderIds.delete(id);
  dirtyFolderIds.add(id);
  programarGuardado(true);
}

function marcarCarpetaEliminada(id) {
  if (!id) return;
  dirtyFolderIds.delete(id);
  deletedFolderIds.add(id);
  programarGuardado(true);
}

function marcarConfigSucia(urgente = true) {
  dirtyConfig = true;
  programarGuardado(urgente);
}

function agregarEvento(tipo, deviceId, data, appTypeOverride) {
  const dev = state.devices[deviceId];
  const appType = appTypeOverride || (dev ? dev.appType : (tipo === 'sistema' ? 'sistema' : 'bot'));
  const ev = { ts: Date.now(), tipo, deviceId, appType, data };
  state.eventos.unshift(ev);
  if (state.eventos.length > MAX_EVENTOS) state.eventos.length = MAX_EVENTOS;
  pendingEventos.push(ev);
  programarGuardado(true);
}

function serializarEstadoSinLogs() {
  const cleanDevices = {};
  for (const id of Object.keys(state.devices)) {
    const copia = Object.assign({}, state.devices[id]);
    delete copia.logs;
    cleanDevices[id] = copia;
  }
  return JSON.stringify({
    devices: cleanDevices,
    admins: state.admins,
    invitaciones: state.invitaciones,
    folders: state.folders,
    eventos: state.eventos,
    compras: state.compras,
    compraStats: state.compraStats,
    manualRate: state.manualRate,
    bcvSource: state.bcvSource,
    bcv: state.bcv,
    keepAlive: state.keepAlive,
  });
}

function construirSentenciasConfig() {
  const now = Date.now();
  return [
    {
      sql: 'INSERT INTO kv_config (k, v, updated_at) VALUES (?, ?, ?) ON CONFLICT(k) DO UPDATE SET v = excluded.v, updated_at = excluded.updated_at',
      args: ['manualRate', String(state.manualRate || 0), now],
    },
    {
      sql: 'INSERT INTO kv_config (k, v, updated_at) VALUES (?, ?, ?) ON CONFLICT(k) DO UPDATE SET v = excluded.v, updated_at = excluded.updated_at',
      args: ['bcvSource', String(state.bcvSource || 'dolares_oficial'), now],
    },
    {
      sql: 'INSERT INTO kv_config (k, v, updated_at) VALUES (?, ?, ?) ON CONFLICT(k) DO UPDATE SET v = excluded.v, updated_at = excluded.updated_at',
      args: ['bcv', JSON.stringify(state.bcv || {}), now],
    },
    {
      sql: 'INSERT INTO kv_config (k, v, updated_at) VALUES (?, ?, ?) ON CONFLICT(k) DO UPDATE SET v = excluded.v, updated_at = excluded.updated_at',
      args: ['compraStats', JSON.stringify(state.compraStats || { ok: 0, fail: 0, totalUsd: 0 }), now],
    },
    {
      sql: 'INSERT INTO kv_config (k, v, updated_at) VALUES (?, ?, ?) ON CONFLICT(k) DO UPDATE SET v = excluded.v, updated_at = excluded.updated_at',
      args: ['keepAlive', JSON.stringify(state.keepAlive || { enabled: false, intervalMin: 10, url: '' }), now],
    },
    {
      sql: 'INSERT INTO kv_config (k, v, updated_at) VALUES (?, ?, ?) ON CONFLICT(k) DO UPDATE SET v = excluded.v, updated_at = excluded.updated_at',
      args: ['admins', JSON.stringify(state.admins || {}), now],
    },
    {
      sql: 'INSERT INTO kv_config (k, v, updated_at) VALUES (?, ?, ?) ON CONFLICT(k) DO UPDATE SET v = excluded.v, updated_at = excluded.updated_at',
      args: ['invitaciones', JSON.stringify(state.invitaciones || {}), now],
    },
  ];
}

async function flushTurso(incluirHeartbeats = false) {
  if (!USE_TURSO || !tursoReady || flushing) return;

  const devIds = Array.from(dirtyDevices);
  const delDevIds = Array.from(deletedDevices);
  const hbIds = incluirHeartbeats ? Array.from(heartbeatDevices) : [];
  const fIds = Array.from(dirtyFolderIds);
  const delFIds = Array.from(deletedFolderIds);
  const comprasBatch = pendingCompras;
  const eventosBatch = pendingEventos;
  const saveCfg = dirtyConfig;

  if (
    !devIds.length &&
    !delDevIds.length &&
    !hbIds.length &&
    !fIds.length &&
    !delFIds.length &&
    !comprasBatch.length &&
    !eventosBatch.length &&
    !saveCfg
  ) {
    return;
  }

  dirtyDevices.clear();
  deletedDevices.clear();
  if (incluirHeartbeats) heartbeatDevices.clear();
  dirtyFolderIds.clear();
  deletedFolderIds.clear();
  pendingCompras = [];
  pendingEventos = [];
  dirtyConfig = false;

  const stmts = [];
  const now = Date.now();

  for (const id of delDevIds) {
    stmts.push({ sql: 'DELETE FROM devices WHERE id = ?', args: [id] });
  }

  const allSaveIds = new Set([...devIds, ...hbIds]);
  for (const id of allSaveIds) {
    const dev = state.devices[id];
    if (!dev) continue;
    stmts.push({
      sql: 'INSERT INTO devices (id, data, updated_at) VALUES (?, ?, ?) ON CONFLICT(id) DO UPDATE SET data = excluded.data, updated_at = excluded.updated_at',
      args: [id, serializarDispositivo(dev), now],
    });
  }

  for (const fid of delFIds) {
    stmts.push({ sql: 'DELETE FROM folders WHERE id = ?', args: [fid] });
  }
  for (const fid of fIds) {
    const f = getFolderById(fid);
    if (!f) continue;
    stmts.push({
      sql: 'INSERT INTO folders (id, name, color, created_at) VALUES (?, ?, ?, ?) ON CONFLICT(id) DO UPDATE SET name = excluded.name, color = excluded.color',
      args: [f.id, f.name, f.color, f.createdAt || now],
    });
  }

  if (saveCfg) {
    stmts.push(...construirSentenciasConfig());
  }

  for (const c of comprasBatch) {
    stmts.push({
      sql: 'INSERT INTO compras (ts, data) VALUES (?, ?)',
      args: [c.ts || now, JSON.stringify(c)],
    });
  }

  for (const e of eventosBatch) {
    stmts.push({
      sql: 'INSERT INTO eventos (ts, data) VALUES (?, ?)',
      args: [e.ts || now, JSON.stringify(e)],
    });
  }

  trimCounter += comprasBatch.length + eventosBatch.length;
  if (trimCounter >= 40) {
    trimCounter = 0;
    stmts.push({
      sql: 'DELETE FROM compras WHERE id NOT IN (SELECT id FROM compras ORDER BY ts DESC, id DESC LIMIT ?)',
      args: [MAX_COMPRAS],
    });
    stmts.push({
      sql: 'DELETE FROM eventos WHERE id NOT IN (SELECT id FROM eventos ORDER BY ts DESC, id DESC LIMIT ?)',
      args: [MAX_EVENTOS],
    });
  }

  flushing = true;
  try {
    await tursoBatchChunked(stmts, 40);
  } catch (e) {
    console.error('Error guardando en Turso (se reintentara):', e.message);
    for (const id of devIds) dirtyDevices.add(id);
    for (const id of delDevIds) deletedDevices.add(id);
    for (const id of hbIds) heartbeatDevices.add(id);
    for (const fid of fIds) dirtyFolderIds.add(fid);
    for (const fid of delFIds) deletedFolderIds.add(fid);
    pendingCompras = comprasBatch.concat(pendingCompras);
    pendingEventos = eventosBatch.concat(pendingEventos);
    if (saveCfg) dirtyConfig = true;
  } finally {
    flushing = false;
  }
}

async function guardarAhora(incluirHeartbeats = false) {
  if (saveTimer) {
    clearTimeout(saveTimer);
    saveTimer = null;
  }
  saveIsUrgent = false;

  if (USE_TURSO && tursoReady) {
    await flushTurso(incluirHeartbeats);
  } else if (USE_UPSTASH) {
    try {
      await upstashCmd(['SET', STATE_KEY, serializarEstadoSinLogs()]);
      lastUpstashSave = Date.now();
    } catch (e) {
      console.error('Error guardando en Upstash:', e.message);
    }
  }

  try {
    fs.mkdirSync(DATA_DIR, { recursive: true });
    fs.writeFileSync(STATE_FILE, serializarEstadoSinLogs());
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
    saveTimer = setTimeout(() => { guardarAhora(false); }, 1000);
    return;
  }

  if (saveTimer) return;
  const espera = USE_TURSO
    ? 5000
    : (USE_UPSTASH ? Math.max(1500, UPSTASH_THROTTLE_MS - (Date.now() - lastUpstashSave)) : 3000);
  saveIsUrgent = false;
  saveTimer = setTimeout(() => { guardarAhora(false); }, espera);
}

async function inicializarEsquemaTurso() {
  await tursoPipeline([
    { sql: 'CREATE TABLE IF NOT EXISTS kv_config (k TEXT PRIMARY KEY, v TEXT NOT NULL, updated_at INTEGER NOT NULL)' },
    { sql: 'CREATE TABLE IF NOT EXISTS folders (id TEXT PRIMARY KEY, name TEXT NOT NULL, color TEXT NOT NULL, created_at INTEGER NOT NULL)' },
    { sql: 'CREATE TABLE IF NOT EXISTS devices (id TEXT PRIMARY KEY, data TEXT NOT NULL, updated_at INTEGER NOT NULL)' },
    { sql: 'CREATE TABLE IF NOT EXISTS compras (id INTEGER PRIMARY KEY AUTOINCREMENT, ts INTEGER NOT NULL, data TEXT NOT NULL)' },
    { sql: 'CREATE TABLE IF NOT EXISTS eventos (id INTEGER PRIMARY KEY AUTOINCREMENT, ts INTEGER NOT NULL, data TEXT NOT NULL)' },
    { sql: 'CREATE INDEX IF NOT EXISTS idx_compras_ts ON compras (ts DESC)' },
    { sql: 'CREATE INDEX IF NOT EXISTS idx_eventos_ts ON eventos (ts DESC)' },
  ]);
}

async function volcarEstadoCompletoATurso() {
  const now = Date.now();
  const stmts = [];

  for (const f of state.folders) {
    stmts.push({
      sql: 'INSERT INTO folders (id, name, color, created_at) VALUES (?, ?, ?, ?) ON CONFLICT(id) DO UPDATE SET name = excluded.name, color = excluded.color',
      args: [f.id, f.name, f.color, f.createdAt || now],
    });
  }

  for (const id of Object.keys(state.devices)) {
    stmts.push({
      sql: 'INSERT INTO devices (id, data, updated_at) VALUES (?, ?, ?) ON CONFLICT(id) DO UPDATE SET data = excluded.data, updated_at = excluded.updated_at',
      args: [id, serializarDispositivo(state.devices[id]), now],
    });
  }

  for (const c of state.compras.slice(0, MAX_COMPRAS).reverse()) {
    stmts.push({
      sql: 'INSERT INTO compras (ts, data) VALUES (?, ?)',
      args: [c.ts || now, JSON.stringify(c)],
    });
  }

  for (const e of state.eventos.slice(0, MAX_EVENTOS).reverse()) {
    stmts.push({
      sql: 'INSERT INTO eventos (ts, data) VALUES (?, ?)',
      args: [e.ts || now, JSON.stringify(e)],
    });
  }

  stmts.push(...construirSentenciasConfig());
  stmts.push({
    sql: 'INSERT INTO kv_config (k, v, updated_at) VALUES (?, ?, ?) ON CONFLICT(k) DO UPDATE SET v = excluded.v, updated_at = excluded.updated_at',
    args: ['migrated', '1', now],
  });

  await tursoBatchChunked(stmts, 40);
}

async function cargarDesdeTurso() {
  await inicializarEsquemaTurso();
  const res = await tursoPipeline([
    { sql: 'SELECT k, v FROM kv_config' },
    { sql: 'SELECT id, name, color, created_at FROM folders ORDER BY created_at ASC' },
    { sql: 'SELECT id, data FROM devices' },
    { sql: 'SELECT data FROM compras ORDER BY ts DESC, id DESC LIMIT ?', args: [MAX_COMPRAS] },
    { sql: 'SELECT data FROM eventos ORDER BY ts DESC, id DESC LIMIT ?', args: [MAX_EVENTOS] },
  ]);

  const cfgMap = {};
  for (const row of res[0].rows) cfgMap[row.k] = row.v;
  const folderRows = res[1].rows;
  const deviceRows = res[2].rows;
  const compraRows = res[3].rows;
  const eventoRows = res[4].rows;

  const tursoVacio = !deviceRows.length && !folderRows.length && cfgMap.migrated !== '1';

  if (tursoVacio && USE_UPSTASH) {
    try {
      const raw = await upstashCmd(['GET', STATE_KEY]);
      if (raw) {
        state = Object.assign(state, JSON.parse(raw));
        normalizarDispositivos();
        await volcarEstadoCompletoATurso();
        tursoReady = true;
        console.log(
          `Migracion automatica completada de Upstash a Turso: ${Object.keys(state.devices).length} dispositivo(s), ${state.folders.length} carpeta(s), ${state.compras.length} compra(s)`
        );
        return;
      }
    } catch (e) {
      console.error('Error leyendo Upstash para migrar a Turso:', e.message);
    }
  }

  if (cfgMap.manualRate !== undefined) state.manualRate = Number(cfgMap.manualRate) || 0;
  if (cfgMap.bcvSource && BCV_ENDPOINTS[cfgMap.bcvSource]) state.bcvSource = cfgMap.bcvSource;
  if (cfgMap.bcv) {
    try { state.bcv = Object.assign(state.bcv, JSON.parse(cfgMap.bcv)); } catch (_) {}
  }
  if (cfgMap.compraStats) {
    try { state.compraStats = Object.assign(state.compraStats, JSON.parse(cfgMap.compraStats)); } catch (_) {}
  }
  if (cfgMap.keepAlive) {
    try { state.keepAlive = Object.assign(state.keepAlive, JSON.parse(cfgMap.keepAlive)); } catch (_) {}
  }
  if (cfgMap.admins) {
    try { state.admins = JSON.parse(cfgMap.admins) || {}; } catch (_) {}
  }
  if (cfgMap.invitaciones) {
    try { state.invitaciones = JSON.parse(cfgMap.invitaciones) || {}; } catch (_) {}
  }

  state.folders = folderRows.map((r) => ({
    id: r.id,
    name: r.name,
    color: r.color,
    createdAt: Number(r.created_at) || Date.now(),
  }));

  state.devices = {};
  for (const r of deviceRows) {
    try {
      const d = JSON.parse(r.data);
      state.devices[r.id] = d;
    } catch (_) {}
  }

  state.compras = [];
  for (const r of compraRows) {
    try { state.compras.push(JSON.parse(r.data)); } catch (_) {}
  }

  state.eventos = [];
  for (const r of eventoRows) {
    try { state.eventos.push(JSON.parse(r.data)); } catch (_) {}
  }

  const huboMigracionInterna = normalizarDispositivos();
  tursoReady = true;

  if (cfgMap.migrated !== '1') {
    await tursoPipeline([
      {
        sql: 'INSERT INTO kv_config (k, v, updated_at) VALUES (?, ?, ?) ON CONFLICT(k) DO UPDATE SET v = excluded.v, updated_at = excluded.updated_at',
        args: ['migrated', '1', Date.now()],
      },
    ]);
  }
  if (huboMigracionInterna) {
    for (const id of Object.keys(state.devices)) marcarDispositivoSucio(id, true);
  }

  console.log(
    `Estado restaurado desde Turso (${Object.keys(state.devices).length} dispositivo(s), ${state.folders.length} carpeta(s))`
  );
}

async function cargarEstado() {
  if (USE_TURSO) {
    try {
      await cargarDesdeTurso();
      try { fs.mkdirSync(APK_DIR, { recursive: true }); } catch (_) {}
      return;
    } catch (e) {
      console.error('Error conectando a Turso (se usa respaldo temporal):', e.message);
      tursoReady = false;
    }
  }

  if (USE_UPSTASH) {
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
        marcarConfigSucia(forzar);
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

// Sesiones de la consola WebView (/m/) — roles: 'matriz' | 'admin'
const mTokens = new Map();

function nuevoTokenM(role, adminId) {
   const tok = crypto.randomBytes(24).toString('hex');
   mTokens.set(tok, { exp: Date.now() + TOKEN_TTL_MS, role, adminId: adminId || '' });
   return tok;
}

function mTokenInfo(req) {
   const h = req.headers['authorization'] || '';
   const m = h.match(/^Bearer ([a-f0-9]+)$/i);
   if (!m) return null;
   const info = mTokens.get(m[1]);
   if (!info || info.exp < Date.now()) { mTokens.delete(m[1]); return null; }
   return info;
}

// ---------------------------------------------------------------------------
// Utilidades HTTP (con compresion gzip opcional)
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

function enviarJson(res, codigo, obj, req) {
  const cuerpo = Buffer.from(JSON.stringify(obj), 'utf8');
  const aceptaGzip = req && /\bgzip\b/i.test(String(req.headers['accept-encoding'] || ''));
  if (aceptaGzip && cuerpo.length > 1024) {
    const gz = zlib.gzipSync(cuerpo, { level: 6 });
    res.writeHead(codigo, {
      'Content-Type': 'application/json; charset=utf-8',
      'Content-Encoding': 'gzip',
      'Vary': 'Accept-Encoding',
      'Cache-Control': 'no-store',
      'Access-Control-Allow-Origin': '*',
      'Access-Control-Allow-Methods': 'GET,POST,OPTIONS',
      'Access-Control-Allow-Headers': 'Content-Type,Authorization',
    });
    return res.end(gz);
  }
  res.writeHead(codigo, {
    'Content-Type': 'application/json; charset=utf-8',
    'Cache-Control': 'no-store',
    'Access-Control-Allow-Origin': '*',
    'Access-Control-Allow-Methods': 'GET,POST,OPTIONS',
    'Access-Control-Allow-Headers': 'Content-Type,Authorization',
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
}

// ---------------------------------------------------------------------------
// Servidor
// ---------------------------------------------------------------------------
const server = http.createServer(async (req, res) => {
  const u = new URL(req.url, 'http://x');
  const ruta = u.pathname;
  registrarBaseDesdeReq(req);

  try {
    // Preflight CORS (consola WebView empaquetada en la APK)
    if (req.method === 'OPTIONS') {
      res.writeHead(204, {
        'Access-Control-Allow-Origin': '*',
        'Access-Control-Allow-Methods': 'GET,POST,OPTIONS',
        'Access-Control-Allow-Headers': 'Content-Type,Authorization',
        'Access-Control-Max-Age': '86400',
      });
      return res.end();
    }

    // ----------------------- Endpoints de la APP ---------------------------
    if (req.method === 'GET' && ruta === '/health') {
      return enviarJson(res, 200, {
        status: 'ok',
        ts: Date.now(),
        uptimeSec: Math.floor(process.uptime()),
        db: USE_TURSO && tursoReady ? 'turso' : (USE_UPSTASH ? 'upstash' : 'local'),
      });
    }

    if (req.method === 'GET' && ruta === '/api/device/check') {
      const deviceId = limpiarDeviceId(u.searchParams.get('deviceId'));
      const appVersion = String(u.searchParams.get('appVersion') || '').slice(0, 32);
      const appVersionCode = parseInt(u.searchParams.get('appVersionCode') || '0', 10) || 0;
      const appParam = String(u.searchParams.get('appType') || '').toLowerCase();
      if (!deviceId) return enviarJson(res, 200, { allowed: false, reason: 'deviceId faltante o invalido' });

      const dev = getDevice(deviceId, true, { appVersion, appType: appParam });
      if (!dev) return enviarJson(res, 429, { allowed: false, reason: 'Limite de dispositivos alcanzado' });

      const cambioVersion =
        (appVersion && dev.appVersion !== appVersion) ||
        (appVersionCode && dev.appVersionCode !== appVersionCode);

      dev.lastSeen = Date.now();
      if (appVersion) dev.appVersion = appVersion;
      if (appVersionCode) dev.appVersionCode = appVersionCode;
      registrarActividad(dev);
      marcarDispositivoSucio(dev.id, cambioVersion);

      const vencido = estaVencido(dev);
      const adminPermitido = adminOk(dev.adminId);
      const sinRegistro = appVersionCode >= 16 && !dev.adminId;
      const permitido = !!dev.allowed && !vencido && adminPermitido && !sinRegistro;
      const motivo = !adminPermitido
        ? 'Administrador suspendido por la Matriz'
        : (sinRegistro
        ? 'Dispositivo no registrado: ingresa tu clave de registro en la app'
        : (!dev.allowed
        ? (dev.reason || 'Acceso revocado por el administrador')
        : (vencido ? 'Licencia vencida. Contacta al administrador para renovar.' : '')));

      const respuesta = { allowed: permitido, reason: motivo };
      if (dev.appType === 'bot' && permitido && dev.pendingCommand) {
        const cmd = dev.pendingCommand;
        dev.pendingCommand = null;
        dev.lastCommandId = cmd.commandId;
        dev.lastCommandAt = Date.now();
        marcarDispositivoSucio(dev.id, true);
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

      const nuevaVer = j.appVersion ? String(j.appVersion).slice(0, 32) : '';
      const nuevoCode = j.appVersionCode ? (parseInt(j.appVersionCode, 10) || 0) : 0;
      const cambioVersion =
        (nuevaVer && dev.appVersion !== nuevaVer) ||
        (nuevoCode && dev.appVersionCode !== nuevoCode);

      dev.lastSeen = Date.now();
      registrarActividad(dev);
      dev.lastStatus = {
        ts: Date.now(),
        screen: String(j.screen || ''),
        monto: Number(j.monto) || 0,
        running: !!j.running,
        details: String(j.details || ''),
      };
      if (nuevaVer) dev.appVersion = nuevaVer;
      if (nuevoCode) dev.appVersionCode = nuevoCode;
      marcarDispositivoSucio(dev.id, cambioVersion);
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
      marcarDispositivoSucio(dev.id, true);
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

      const compraObj = {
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
      };
      state.compras.unshift(compraObj);
      if (state.compras.length > MAX_COMPRAS) state.compras.length = MAX_COMPRAS;
      pendingCompras.push(compraObj);
      // Retencion de compras: 1 mes (lo anterior se descarta del listado)
      const limite30d = ahora - 30 * 24 * 3600 * 1000;
      while (state.compras.length && Number(state.compras[state.compras.length - 1].ts || 0) < limite30d) {
        state.compras.pop();
      }

      marcarDispositivoSucio(dev.id, true);
      marcarConfigSucia(true);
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
      const aceptaGzip = /\bgzip\b/i.test(String(req.headers['accept-encoding'] || ''));
      if (aceptaGzip && html.length > 1024) {
        const gz = zlib.gzipSync(html, { level: 6 });
        res.writeHead(200, {
          'Content-Type': 'text/html; charset=utf-8',
          'Content-Encoding': 'gzip',
          'Vary': 'Accept-Encoding',
          'Cache-Control': 'no-store',
        });
        return res.end(gz);
      }
      res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-store' });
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
          const aOk = adminOk(d.adminId);
          const resumen = Object.assign({}, d, {
            appType: d.appType === 'bdv' ? 'bdv' : 'bot',
            rawDeviceId: d.rawDeviceId || quitarPrefijoBdv(id),
            reportando: d.lastSeen > 0 && (ahora - d.lastSeen) < HEARTBEAT_MS,
            sinReporteMs: d.lastSeen > 0 ? Math.max(0, ahora - d.lastSeen) : 0,
            expired: vencido,
            adminId: d.adminId || '',
            adminNombre: d.adminId ? nombreAdmin(d.adminId) : '',
            adminOk: aOk,
            effectiveAllowed: !!d.allowed && !vencido && aOk,
            logCount: Array.isArray(d.logs) ? d.logs.length : 0,
          });
          delete resumen.logs;
          dispositivos[id] = resumen;
        }
          return enviarJson(res, 200, {
            devices: dispositivos,
            admins: Object.values(state.admins).map((a) => ({
              id: a.id,
              nombre: a.nombre,
              activo: !!a.activo,
              claveActiva: !!a.claveActiva,
              creadoEn: a.creadoEn,
              revocadoEn: a.revocadoEn || 0,
              telefonos: dispositivosDeAdmin(a.id).length,
            })),
            invitaciones: Object.values(state.invitaciones),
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
          keepAlive: obtenerResumenKeepAlive(),
          serverInfo: {
            uptimeSec: Math.floor(process.uptime()),
            memMb: Math.round((process.memoryUsage().rss / 1048576) * 10) / 10,
            db: USE_TURSO && tursoReady ? 'turso' : (USE_UPSTASH ? 'upstash' : 'local'),
          },
        }, req);
      }

      if (req.method === 'POST' && ruta === '/panel/api/keepalive') {
        const j = (await leerJson(req, 4096)) || {};
        if (j.pingNow) {
          const resultado = await ejecutarKeepAlivePing('manual');
          return enviarJson(res, 200, { ok: true, resultado, keepAlive: obtenerResumenKeepAlive() });
        }

        if (j.enabled !== undefined) state.keepAlive.enabled = !!j.enabled;
        if (j.intervalMin !== undefined) {
          const mins = parseInt(j.intervalMin, 10);
          state.keepAlive.intervalMin = isFinite(mins) ? Math.max(1, Math.min(14, mins)) : 10;
        }
        if (j.url !== undefined) {
          const rawUrl = String(j.url || '').trim();
          if (rawUrl && !limpiarUrlBase(rawUrl)) {
            return enviarJson(res, 400, { error: 'La URL debe empezar por https:// (ej: https://bdv-auto-manager.onrender.com)' });
          }
          state.keepAlive.url = limpiarUrlBase(rawUrl);
        }

        reprogramarKeepAlive();
        marcarConfigSucia(true);
        agregarEvento('sistema', '', {
          info: state.keepAlive.enabled
            ? `Keep-Alive activado (cada ${state.keepAlive.intervalMin} min → ${obtenerUrlKeepAlive()})`
            : 'Keep-Alive del servidor desactivado',
        }, 'sistema');
        return enviarJson(res, 200, { ok: true, keepAlive: obtenerResumenKeepAlive() });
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
          marcarCarpetaSucia(folder.id);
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
        marcarCarpetaSucia(folder.id);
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
            marcarDispositivoSucio(devId, true);
            moved += 1;
          }
        }
        marcarCarpetaEliminada(id);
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
        if (!['START', 'STOP', 'WAKE', 'UPDATE', 'MONTO'].includes(cmd)) {
          return enviarJson(res, 400, { error: 'Comando invalido (START, STOP, WAKE, UPDATE, MONTO)' });
        }
        let monto = Number(j.monto) || 0;
        if (monto < 0) monto = 0;
        if (monto > 500) monto = 500;
        dev.pendingCommand = {
          command: cmd,
          monto,
          commandId: 'c-' + Date.now().toString(36) + Math.random().toString(36).slice(2, 7),
        };
        marcarDispositivoSucio(dev.id, true);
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
        if (!['START', 'STOP', 'WAKE', 'UPDATE', 'MONTO'].includes(cmd)) {
          return enviarJson(res, 400, { error: 'Comando invalido (START, STOP, WAKE, UPDATE, MONTO)' });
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
          marcarDispositivoSucio(dev.id, true);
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

        marcarDispositivoSucio(dev.id, true);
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
        marcarDispositivoEliminado(id);
        agregarEvento('dispositivo', id, { info: `Dispositivo eliminado del panel (${label})` }, appType);
        return enviarJson(res, 200, { ok: true });
      }

      if (req.method === 'POST' && ruta === '/panel/api/allow') {
        const j = (await leerJson(req, 8192)) || {};
        const dev = state.devices[limpiarDeviceId(j.deviceId)];
        if (!dev) return enviarJson(res, 404, { error: 'Dispositivo no encontrado' });
        dev.allowed = !!j.allowed;
        dev.reason = dev.allowed ? '' : String(j.reason || 'Acceso revocado por el administrador');
        marcarDispositivoSucio(dev.id, true);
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
          marcarConfigSucia(true);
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
        marcarConfigSucia(true);
        agregarEvento('sistema', '', {
          info: state.manualRate > 0 ? `Tasa BCV manual: ${state.manualRate}` : 'Tasa BCV manual desactivada (automatica)',
        }, 'sistema');
        return enviarJson(res, 200, { ok: true, manualRate: state.manualRate });
      }

      if (req.method === 'GET' && ruta === '/panel/api/logs') {
        const dev = state.devices[limpiarDeviceId(u.searchParams.get('deviceId'))];
        if (!dev) return enviarJson(res, 404, { error: 'Dispositivo no encontrado' });
        return enviarJson(res, 200, { logs: dev.logs.slice(-200) }, req);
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

      // ------------- Matriz / Super Admin (gestion desde el SERVIDOR) -------
      if (req.method === 'POST' && ruta === '/panel/api/madmins') {
        const j = (await leerJson(req, 4096)) || {};
        const nombre = String(j.nombre || '').trim().slice(0, 40);
        const clave = String(j.clave || '').trim();
        if (!nombre || clave.length < 4) {
          return enviarJson(res, 400, { error: 'Nombre y clave (min 4 caracteres) obligatorios' });
        }
        const id = 'adm-' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6);
        state.admins[id] = { id, nombre, claveHash: sha256hex(clave), activo: true, claveActiva: true, creadoEn: Date.now(), revocadoEn: 0 };
        marcarConfigSucia(true);
        agregarEvento('sistema', '', { info: `[Matriz/Servidor] Admin creado: ${nombre} (${id})` }, 'sistema');
        return enviarJson(res, 200, { ok: true, adminId: id, nombre });
      }

      if (req.method === 'POST' && ruta === '/panel/api/madmin') {
        const j = (await leerJson(req, 4096)) || {};
        const a = state.admins[String(j.adminId || '')];
        if (!a) return enviarJson(res, 404, { error: 'Admin no encontrado' });
        a.activo = !!j.activo;
        a.revocadoEn = a.activo ? 0 : Date.now();
        marcarConfigSucia(true);
        agregarEvento('sistema', '', { info: `[Matriz/Servidor] Admin ${a.activo ? 'ACTIVADO' : 'SUSPENDIDO'}: ${a.nombre}` }, 'sistema');
        return enviarJson(res, 200, { ok: true });
      }

      if (req.method === 'POST' && ruta === '/panel/api/madmin-clave') {
        const j = (await leerJson(req, 4096)) || {};
        const a = state.admins[String(j.adminId || '')];
        if (!a) return enviarJson(res, 404, { error: 'Admin no encontrado' });
        const accion = String(j.accion || '');
        if (accion === 'revocar') {
          a.claveActiva = false;
          a.activo = false;
          a.revocadoEn = Date.now();
          marcarConfigSucia(true);
          agregarEvento('sistema', '', { info: `[Matriz/Servidor] Clave de admin REVOCADA: ${a.nombre} (sus telefonos quedan bloqueados)` }, 'sistema');
          return enviarJson(res, 200, { ok: true });
        }
        if (accion === 'reemitir') {
          const clave = String(j.clave || '').trim();
          if (clave.length < 4) return enviarJson(res, 400, { error: 'Clave nueva muy corta (min 4)' });
          a.claveHash = sha256hex(clave);
          a.claveActiva = true;
          a.activo = true;
          a.revocadoEn = 0;
          marcarConfigSucia(true);
          agregarEvento('sistema', '', { info: `[Matriz/Servidor] Clave de admin REEMITIDA: ${a.nombre}` }, 'sistema');
          return enviarJson(res, 200, { ok: true });
        }
        return enviarJson(res, 400, { error: 'accion invalida' });
      }

      if (req.method === 'POST' && ruta === '/panel/api/invitar') {
        const j = (await leerJson(req, 4096)) || {};
        const adminId = String(j.adminId || '');
        if (!state.admins[adminId]) return enviarJson(res, 404, { error: 'Admin no encontrado' });
        const usos = Math.max(1, Math.min(500, parseInt(j.usos, 10) || 5));
        let expiraHoras = parseInt(j.expiraHoras, 10);
        if (!isFinite(expiraHoras)) expiraHoras = 168;
        expiraHoras = Math.max(0, Math.min(24 * 365, expiraHoras));
        let code = 'inv-' + Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
        const customCode = String(j.code || '').trim();
        if (customCode) {
          if (!/^[A-Za-z0-9\-_]{4,40}$/.test(customCode)) {
            return enviarJson(res, 400, { error: 'La clave debe tener entre 4 y 40 caracteres (letras, numeros, guion o guion bajo)' });
          }
          if (state.invitaciones[customCode]) {
            return enviarJson(res, 409, { error: 'Esa clave ya existe; revocala antes o elige otra' });
          }
          code = customCode;
        }
        state.invitaciones[code] = {
          code, adminId, usos, usados: 0,
          creadoEn: Date.now(),
          expiraEn: expiraHoras > 0 ? Date.now() + expiraHoras * 3600 * 1000 : 0,
          revocada: false,
        };
        marcarConfigSucia(true);
        agregarEvento('sistema', '', { info: `[Matriz/Servidor] Invitacion creada para ${nombreAdmin(adminId)}: ${code} (${usos} usos, ${expiraHoras > 0 ? expiraHoras + 'h' : 'sin caducidad'})` }, 'sistema');
        return enviarJson(res, 200, { ok: true, code, usos, expiraHoras });
      }

      if (req.method === 'POST' && ruta === '/panel/api/invitar-revocar') {
        const j = (await leerJson(req, 4096)) || {};
        const inv = state.invitaciones[String(j.code || '')];
        if (!inv) return enviarJson(res, 404, { error: 'Invitacion no encontrada' });
        inv.revocada = true;
        marcarConfigSucia(true);
        agregarEvento('sistema', '', { info: `[Matriz/Servidor] Invitacion revocada: ${inv.code}` }, 'sistema');
        return enviarJson(res, 200, { ok: true });
      }

      if (req.method === 'POST' && ruta === '/panel/api/asignar') {
        const j = (await leerJson(req, 8192)) || {};
        const dev = state.devices[limpiarDeviceId(j.deviceId)];
        if (!dev) return enviarJson(res, 404, { error: 'Dispositivo no encontrado' });
        const adminId = String(j.adminId || '');
        if (!state.admins[adminId]) return enviarJson(res, 404, { error: 'Admin no encontrado' });
        dev.adminId = adminId;
        marcarDispositivoSucio(dev.id, true);
        agregarEvento('dispositivo', dev.id, { info: `[Matriz/Servidor] Asignado a ${nombreAdmin(adminId)}` }, dev.appType);
        return enviarJson(res, 200, { ok: true });
      }

      if (req.method === 'POST' && ruta === '/panel/api/invitar-eliminar') {
        const j = (await leerJson(req, 4096)) || {};
        const code = String(j.code || '');
        if (!state.invitaciones[code]) return enviarJson(res, 404, { error: 'Invitacion no encontrada' });
        delete state.invitaciones[code];
        marcarConfigSucia(true);
        agregarEvento('sistema', '', { info: `[Matriz/Servidor] Invitacion eliminada: ${code}` }, 'sistema');
        return enviarJson(res, 200, { ok: true });
      }

      if (req.method === 'POST' && ruta === '/panel/api/madmin-eliminar') {
        const j = (await leerJson(req, 4096)) || {};
        const a = state.admins[String(j.adminId || '')];
        if (!a) return enviarJson(res, 404, { error: 'Admin no encontrado' });
        const n = dispositivosDeAdmin(a.id).length;
        if (n > 0) {
          return enviarJson(res, 400, { error: `El admin tiene ${n} telefono(s) asignado(s). Reasignalos a otro admin antes de eliminarlo.` });
        }
        delete state.admins[a.id];
        for (const code of Object.keys(state.invitaciones)) {
          if (state.invitaciones[code].adminId === a.id) delete state.invitaciones[code];
        }
        marcarConfigSucia(true);
        agregarEvento('sistema', '', { info: `[Matriz/Servidor] Admin eliminado: ${a.nombre} (${a.id}) y sus claves` }, 'sistema');
        return enviarJson(res, 200, { ok: true });
      }

      if (req.method === 'POST' && ruta === '/panel/api/limpiar') {
        const ahora = Date.now();
        let admins = 0;
        for (const id of Object.keys(state.admins)) {
          if (dispositivosDeAdmin(id).length === 0) { delete state.admins[id]; admins += 1; }
        }
        let claves = 0;
        for (const code of Object.keys(state.invitaciones)) {
          const inv = state.invitaciones[code];
          const agotada = inv.usados >= inv.usos;
          const vencida = inv.expiraEn > 0 && ahora > inv.expiraEn;
          const huerfana = !state.admins[inv.adminId];
          if (inv.revocada || agotada || vencida || huerfana) { delete state.invitaciones[code]; claves += 1; }
        }
        marcarConfigSucia(true);
        agregarEvento('sistema', '', { info: `[Matriz/Servidor] Limpieza: ${claves} clave(s) y ${admins} admin(s) no usados eliminados` }, 'sistema');
        return enviarJson(res, 200, { ok: true, claves, admins });
      }

      return enviarJson(res, 404, { error: 'Ruta de panel desconocida' });
    }

    // ---------------- Registro por invitacion (APK) ------------------------
    if (req.method === 'POST' && ruta === '/api/register') {
      const j = (await leerJson(req, 4096)) || {};
      const deviceId = limpiarDeviceId(j.deviceId);
      const code = String(j.code || '').trim();
      if (!deviceId || !code) return enviarJson(res, 400, { error: 'deviceId o codigo de invitacion faltante' });

      const inv = state.invitaciones[code];
      const ahora = Date.now();
      if (!inv || inv.revocada || inv.usados >= inv.usos || (inv.expiraEn > 0 && ahora > inv.expiraEn)) {
        return enviarJson(res, 400, { error: 'Invitacion invalida, agotada o vencida' });
      }

      const dev = getDevice(deviceId, true, { appType: 'bot' });
      if (!dev) return enviarJson(res, 429, { error: 'Limite de dispositivos alcanzado' });

      const adminPrev = dev.adminId || '';
      dev.adminId = inv.adminId;
      dev.allowed = true;
      dev.reason = '';
      inv.usados += 1;
      registrarActividad(dev);
      marcarDispositivoSucio(dev.id, true);
      marcarConfigSucia(true);
      agregarEvento('dispositivo', dev.id, {
        info: `Registrado con invitacion de ${nombreAdmin(inv.adminId)}${adminPrev && adminPrev !== inv.adminId ? ' (reasignado)' : ''}`,
      }, 'bot');
      return enviarJson(res, 200, { ok: true, admin: nombreAdmin(inv.adminId), adminId: inv.adminId });
    }

    // ---------------- Consola Admin / Matriz (WebView APK) ------------------
    if (req.method === 'POST' && ruta === '/m/api/login') {
      const ip = obtenerIp(req);
      if (estaBloqueadoLogin(ip)) {
        return enviarJson(res, 429, { error: 'Demasiados intentos fallidos. Intenta nuevamente en 15 minutos.' });
      }
      const j = (await leerJson(req, 4096)) || {};
      const clave = String((j && j.clave) || '');
      if (!clave) { registrarFalloLogin(ip); return enviarJson(res, 401, { error: 'Clave incorrecta' }); }

      if (clavesIguales(clave, MATRIX_PASSWORD)) {
        loginIntentos.delete(ip);
        return enviarJson(res, 200, { token: nuevoTokenM('matriz', ''), role: 'matriz', nombre: 'Matriz' });
      }

      for (const adminId of Object.keys(state.admins)) {
        const a = state.admins[adminId];
        if (a.activo && a.claveActiva && a.claveHash && claveHashIguales(clave, a.claveHash)) {
          loginIntentos.delete(ip);
          return enviarJson(res, 200, { token: nuevoTokenM('admin', adminId), role: 'admin', nombre: a.nombre, adminId });
        }
      }
      registrarFalloLogin(ip);
      return enviarJson(res, 401, { error: 'Clave incorrecta' });
    }

    if (req.method === 'POST' && ruta === '/m/api/logout') {
      const h = req.headers['authorization'] || '';
      const m = h.match(/^Bearer ([a-f0-9]+)$/i);
      if (m) mTokens.delete(m[1]);
      return enviarJson(res, 200, { ok: true });
    }

    if (ruta.startsWith('/m/')) {
      const auth = mTokenInfo(req);
      if (!auth) return enviarJson(res, 401, { error: 'No autorizado' });
      const esMatriz = auth.role === 'matriz';

      // ---- Estado (filtrado por rol) ----
      if (req.method === 'GET' && ruta === '/m/api/state') {
        const ahora = Date.now();
        const tasa = await obtenerTasaBcv();
        const resumenDev = (d) => {
          const vencido = estaVencido(d, ahora);
          const aOk = adminOk(d.adminId);
          const copia = Object.assign({}, d, {
            reportando: d.lastSeen > 0 && (ahora - d.lastSeen) < HEARTBEAT_MS,
            sinReporteMs: d.lastSeen > 0 ? Math.max(0, ahora - d.lastSeen) : 0,
            expired: vencido,
            adminOk: aOk,
            adminNombre: d.adminId ? nombreAdmin(d.adminId) : '',
            effectiveAllowed: !!d.allowed && !vencido && aOk,
          });
          delete copia.logs;
          return copia;
        };

        if (esMatriz) {
          const admins = Object.values(state.admins).map((a) => ({
            id: a.id,
            nombre: a.nombre,
            activo: !!a.activo,
            claveActiva: !!a.claveActiva,
            creadoEn: a.creadoEn,
            revocadoEn: a.revocadoEn || 0,
            telefonos: dispositivosDeAdmin(a.id).length,
          }));
          const devices = {};
          for (const id of Object.keys(state.devices)) devices[id] = resumenDev(state.devices[id]);
          return enviarJson(res, 200, {
            role: 'matriz',
            admins,
            devices,
            invitaciones: Object.values(state.invitaciones),
            compras: state.compras.slice(0, 100),
            compraStats: state.compraStats,
            eventos: state.eventos.slice(0, 80),
            bcv: tasa,
            heartbeatMs: HEARTBEAT_MS,
          }, req);
        }

        const admin = state.admins[auth.adminId];
        if (!admin) return enviarJson(res, 401, { error: 'Admin inexistente' });
        const devices = {};
        for (const d of dispositivosDeAdmin(auth.adminId)) devices[d.id] = resumenDev(d);
        const idsAdmin = new Set(Object.keys(devices));
        return enviarJson(res, 200, {
          role: 'admin',
          nombre: admin.nombre,
          adminId: admin.id,
          adminActivo: !!(admin.activo && admin.claveActiva),
          devices,
          invitaciones: Object.values(state.invitaciones).filter((i) => i.adminId === auth.adminId),
          compras: state.compras.filter((c) => idsAdmin.has(c.deviceId)).slice(0, 100),
          eventos: state.eventos.filter((e) => idsAdmin.has(e.deviceId)).slice(0, 60),
          bcv: tasa,
          heartbeatMs: HEARTBEAT_MS,
        }, req);
      }

      // ---- Crear admin (Matriz) ----
      if (req.method === 'POST' && ruta === '/m/api/madmins') {
        if (!esMatriz) return enviarJson(res, 403, { error: 'Solo la Matriz' });
        const j = (await leerJson(req, 4096)) || {};
        const nombre = String(j.nombre || '').trim().slice(0, 40);
        const clave = String(j.clave || '').trim();
        if (!nombre || clave.length < 4) {
          return enviarJson(res, 400, { error: 'Nombre y clave (min 4 caracteres) obligatorios' });
        }
        const id = 'adm-' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6);
        state.admins[id] = { id, nombre, claveHash: sha256hex(clave), activo: true, claveActiva: true, creadoEn: Date.now(), revocadoEn: 0 };
        marcarConfigSucia(true);
        agregarEvento('sistema', '', { info: `Admin creado: ${nombre} (${id})` }, 'sistema');
        return enviarJson(res, 200, { ok: true, adminId: id, nombre });
      }

      // ---- Activar / suspender admin (Matriz; suspender bloquea sus telefonos) ----
      if (req.method === 'POST' && ruta === '/m/api/madmin') {
        if (!esMatriz) return enviarJson(res, 403, { error: 'Solo la Matriz' });
        const j = (await leerJson(req, 4096)) || {};
        const a = state.admins[String(j.adminId || '')];
        if (!a) return enviarJson(res, 404, { error: 'Admin no encontrado' });
        a.activo = !!j.activo;
        a.revocadoEn = a.activo ? 0 : Date.now();
        marcarConfigSucia(true);
        agregarEvento('sistema', '', { info: `Admin ${a.activo ? 'ACTIVADO' : 'SUSPENDIDO'}: ${a.nombre}` }, 'sistema');
        return enviarJson(res, 200, { ok: true });
      }

      // ---- Revocar / reemitir clave de admin (Matriz). Revocar TAMBIEN bloquea sus telefonos. ----
      if (req.method === 'POST' && ruta === '/m/api/madmin-clave') {
        if (!esMatriz) return enviarJson(res, 403, { error: 'Solo la Matriz' });
        const j = (await leerJson(req, 4096)) || {};
        const a = state.admins[String(j.adminId || '')];
        if (!a) return enviarJson(res, 404, { error: 'Admin no encontrado' });
        const accion = String(j.accion || '');
        if (accion === 'revocar') {
          a.claveActiva = false;
          a.activo = false;
          a.revocadoEn = Date.now();
          marcarConfigSucia(true);
          agregarEvento('sistema', '', { info: `Clave de admin REVOCADA: ${a.nombre} (sus telefonos quedan bloqueados)` }, 'sistema');
          return enviarJson(res, 200, { ok: true });
        }
        if (accion === 'reemitir') {
          const clave = String(j.clave || '').trim();
          if (clave.length < 4) return enviarJson(res, 400, { error: 'Clave nueva muy corta (min 4)' });
          a.claveHash = sha256hex(clave);
          a.claveActiva = true;
          a.activo = true;
          a.revocadoEn = 0;
          marcarConfigSucia(true);
          agregarEvento('sistema', '', { info: `Clave de admin REEMITIDA: ${a.nombre}` }, 'sistema');
          return enviarJson(res, 200, { ok: true });
        }
        return enviarJson(res, 400, { error: 'accion invalida' });
      }

      // ---- Activar/revocar usuario (Matriz: cualquiera; Admin: solo suyos) ----
      if (req.method === 'POST' && ruta === '/m/api/usuario') {
        const j = (await leerJson(req, 8192)) || {};
        const dev = state.devices[limpiarDeviceId(j.deviceId)];
        if (!dev) return enviarJson(res, 404, { error: 'Dispositivo no encontrado' });
        if (!esMatriz && dev.adminId !== auth.adminId) {
          return enviarJson(res, 403, { error: 'No es tu dispositivo' });
        }
        dev.allowed = !!j.allowed;
        dev.reason = dev.allowed ? '' : String(j.reason || 'Revocado por el administrador');
        marcarDispositivoSucio(dev.id, true);
        agregarEvento('dispositivo', dev.id, { info: dev.allowed ? 'Usuario ACTIVADO' : 'Usuario REVOCADO: ' + dev.reason }, dev.appType);
        return enviarJson(res, 200, { ok: true });
      }

      // ---- Activacion masiva (Admin: todos sus telefonos) ----
      if (req.method === 'POST' && ruta === '/m/api/masiva') {
        if (esMatriz) return enviarJson(res, 400, { error: 'La Matriz opera por usuario o por admin' });
        const j = (await leerJson(req, 4096)) || {};
        const activar = !!j.activar;
        let count = 0;
        for (const d of dispositivosDeAdmin(auth.adminId)) {
          d.allowed = activar;
          d.reason = activar ? '' : 'Revocado masivamente por el admin';
          marcarDispositivoSucio(d.id, true);
          count += 1;
        }
        const admin = state.admins[auth.adminId];
        agregarEvento('sistema', '', { info: `Admin ${admin ? admin.nombre : ''}: ${activar ? 'ACTIVACION' : 'REVOCACION'} masiva sobre ${count} telefono(s)` }, 'sistema');
        return enviarJson(res, 200, { ok: true, count });
      }

      // ---- Comando masivo (Admin: todos sus telefonos permitidos; Matriz: todos) ----
      if (req.method === 'POST' && ruta === '/m/api/masiva-comando') {
        const j = (await leerJson(req, 4096)) || {};
        const cmd = String(j.command || 'START').toUpperCase();
        if (!['START', 'STOP', 'WAKE', 'MONTO'].includes(cmd)) {
          return enviarJson(res, 400, { error: 'Comando masivo invalido (START, STOP, WAKE, MONTO)' });
        }
        let monto = Number(j.monto) || 0;
        if (monto < 0) monto = 0;
        if (monto > 500) monto = 500;
        const ahora = Date.now();
        const objetivo = esMatriz ? Object.values(state.devices) : dispositivosDeAdmin(auth.adminId);
        let count = 0;
        let total = 0;
        for (const d of objetivo) {
          if (!d || d.appType === 'bdv') continue;
          total += 1;
          // solo telefonos con permiso efectivo
          if (!d.allowed || estaVencido(d, ahora) || !adminOk(d.adminId)) continue;
          d.pendingCommand = { command: cmd, monto: (cmd === 'START' || cmd === 'MONTO') ? monto : 0, commandId: 'mc-' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6) };
          marcarDispositivoSucio(d.id, true);
          count += 1;
        }
        agregarEvento('comando', '', { command: cmd, monto: (cmd === 'START' || cmd === 'MONTO') ? monto : 0, info: `${esMatriz ? 'Matriz' : 'Admin'} envio ${cmd} masivo a ${count}/${total} telefono(s)` }, 'bot');
        return enviarJson(res, 200, { ok: true, count, total });
      }

      // ---- Comandos (Admin: suyos; Matriz: cualquiera) ----
      if (req.method === 'POST' && ruta === '/m/api/comando') {
        const j = (await leerJson(req, 8192)) || {};
        const dev = state.devices[limpiarDeviceId(j.deviceId)];
        const cmd = String(j.command || '').toUpperCase();
        if (!dev) return enviarJson(res, 404, { error: 'Dispositivo no encontrado' });
        if (!esMatriz && dev.adminId !== auth.adminId) {
          return enviarJson(res, 403, { error: 'No es tu dispositivo' });
        }
        if (dev.appType === 'bdv') return enviarJson(res, 400, { error: 'BDV Mod no admite comandos' });
        if (!['START', 'STOP', 'WAKE', 'UPDATE', 'MONTO'].includes(cmd)) {
          return enviarJson(res, 400, { error: 'Comando invalido (START, STOP, WAKE, UPDATE, MONTO)' });
        }
        let monto = Number(j.monto) || 0;
        if (monto < 0) monto = 0;
        if (monto > 500) monto = 500;
        dev.pendingCommand = { command: cmd, monto, commandId: 'mc-' + Date.now().toString(36) + Math.random().toString(36).slice(2, 6) };
        marcarDispositivoSucio(dev.id, true);
        agregarEvento('comando', dev.id, { command: cmd, monto, info: esMatriz ? 'Orden de la Matriz' : 'Orden del admin' }, 'bot');
        return enviarJson(res, 200, { ok: true, entregara: 'en el siguiente poll (~4 s)' });
      }

      // ---- Invitaciones (Admin crea las suyas; Matriz para cualquier admin) ----
      if (req.method === 'POST' && ruta === '/m/api/invitar') {
        if (!esMatriz) return enviarJson(res, 403, { error: 'Las claves se establecen desde el servidor (Matriz)' });
        const j = (await leerJson(req, 4096)) || {};
        const adminId = esMatriz ? String(j.adminId || '') : auth.adminId;
        if (!state.admins[adminId]) return enviarJson(res, 404, { error: 'Admin no encontrado' });
        const usos = Math.max(1, Math.min(500, parseInt(j.usos, 10) || 5));
        let expiraHoras = parseInt(j.expiraHoras, 10);
        if (!isFinite(expiraHoras)) expiraHoras = 168;
        expiraHoras = Math.max(0, Math.min(24 * 365, expiraHoras)); // 0 = sin caducidad
        let code = 'inv-' + Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
        const customCode = String(j.code || '').trim();
        if (customCode) {
          if (!/^[A-Za-z0-9\-_]{4,40}$/.test(customCode)) {
            return enviarJson(res, 400, { error: 'La clave debe tener entre 4 y 40 caracteres (letras, numeros, guion o guion bajo)' });
          }
          if (state.invitaciones[customCode]) {
            return enviarJson(res, 409, { error: 'Esa clave ya existe; revocala antes o elige otra' });
          }
          code = customCode;
        }
        state.invitaciones[code] = {
          code, adminId, usos, usados: 0,
          creadoEn: Date.now(),
          expiraEn: expiraHoras > 0 ? Date.now() + expiraHoras * 3600 * 1000 : 0,
          revocada: false,
        };
        marcarConfigSucia(true);
        agregarEvento('sistema', '', { info: `Invitacion creada por ${esMatriz ? 'Matriz' : nombreAdmin(adminId)}: ${code} (${usos} usos, ${expiraHoras > 0 ? expiraHoras + 'h' : 'sin caducidad'})` }, 'sistema');
        return enviarJson(res, 200, { ok: true, code, usos, expiraHoras });
      }

      if (req.method === 'POST' && ruta === '/m/api/invitar-revocar') {
        if (!esMatriz) return enviarJson(res, 403, { error: 'Las claves se gestionan desde el servidor (Matriz)' });
        const j = (await leerJson(req, 4096)) || {};
        const inv = state.invitaciones[String(j.code || '')];
        if (!inv) return enviarJson(res, 404, { error: 'Invitacion no encontrada' });
        if (!esMatriz && inv.adminId !== auth.adminId) {
          return enviarJson(res, 403, { error: 'No es tu invitacion' });
        }
        inv.revocada = true;
        marcarConfigSucia(true);
        agregarEvento('sistema', '', { info: `Invitacion revocada: ${inv.code}` }, 'sistema');
        return enviarJson(res, 200, { ok: true });
      }

      // ---- Asignar dispositivo sin admin (Matriz) ----
      if (req.method === 'POST' && ruta === '/m/api/asignar') {
        if (!esMatriz) return enviarJson(res, 403, { error: 'Solo la Matriz' });
        const j = (await leerJson(req, 8192)) || {};
        const dev = state.devices[limpiarDeviceId(j.deviceId)];
        if (!dev) return enviarJson(res, 404, { error: 'Dispositivo no encontrado' });
        const adminId = String(j.adminId || '');
        if (!state.admins[adminId]) return enviarJson(res, 404, { error: 'Admin no encontrado' });
        dev.adminId = adminId;
        marcarDispositivoSucio(dev.id, true);
        agregarEvento('dispositivo', dev.id, { info: `Asignado a ${nombreAdmin(adminId)}` }, dev.appType);
        return enviarJson(res, 200, { ok: true });
      }

      // ---- Sesiones diarias de un dispositivo ----
      if (req.method === 'GET' && ruta === '/m/api/sesiones') {
        const dev = state.devices[limpiarDeviceId(u.searchParams.get('deviceId'))];
        if (!dev) return enviarJson(res, 404, { error: 'Dispositivo no encontrado' });
        if (!esMatriz && dev.adminId !== auth.adminId) {
          return enviarJson(res, 403, { error: 'No es tu dispositivo' });
        }
        return enviarJson(res, 200, { sesiones: (dev.sesHist || []).slice(-30) }, req);
      }

      return enviarJson(res, 404, { error: 'Ruta de consola desconocida' });
    }

    return enviarJson(res, 404, { error: 'No encontrado' });
  } catch (e) {
    console.error('Error en', req.method, ruta, e);
    return enviarJson(res, 500, { error: 'Error interno' });
  }
});

// Sincronizacion periodica de heartbeats en segundo plano (cada 15 min)
const hbTimer = setInterval(() => {
  if (USE_TURSO && tursoReady && heartbeatDevices.size > 0) {
    flushTurso(true).catch(() => {});
  }
}, HEARTBEAT_FLUSH_MS);
if (hbTimer.unref) hbTimer.unref();

async function apagarLimpio() {
  clearInterval(hbTimer);
  if (kaTimer) clearInterval(kaTimer);
  try { await guardarAhora(true); } catch (_) {}
  process.exit(0);
}
process.on('SIGTERM', apagarLimpio);
process.on('SIGINT', apagarLimpio);

cargarEstado().then(() => {
  reprogramarKeepAlive();
  server.listen(PORT, () => {
    const modoDb = USE_TURSO && tursoReady
      ? 'Turso SQLite (tablas por fila)'
      : (USE_UPSTASH ? 'Upstash Redis (respaldo)' : 'Local (efimera en Render Free)');
    console.log('BDV Auto — Host Manager escuchando en el puerto', PORT);
    console.log('Panel: http://localhost:' + PORT + '/');
    console.log('Persistencia:', modoDb);
    console.log(
      'Keep-Alive:',
      state.keepAlive.enabled ? `ACTIVO (cada ${state.keepAlive.intervalMin} min)` : 'inactivo'
    );
    console.log(
      'Contrasena del manager:',
      MANAGER_PASSWORD === 'bdv-manager-2026'
        ? '(por defecto bdv-manager-2026, define MANAGER_PASSWORD para cambiarla)'
        : '(personalizada)'
    );
  });
});
