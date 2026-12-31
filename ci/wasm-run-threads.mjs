#!/usr/bin/env node
// WASI-threads runner for WebAssembly modules compiled with `--target=wasm --target-feature=+atomics`.
// Uses Node.js `node:wasi` + a persistent reusable `node:worker_threads` pool parked on a
// SharedArrayBuffer dispatch table (`Atomics.wait`/`Atomics.notify`) with shared `WebAssembly.Memory`.

import fs from 'node:fs';
import os from 'node:os';
import { WASI } from 'node:wasi';
import { Worker, isMainThread, workerData } from 'node:worker_threads';

const MAX_POOL = 128;
const HDR_SIZE = 4;
const SLOT_STRIDE = 4;
const HDR_TID = 0;
const HDR_CREATED = 1;

const SLOT_UNINIT = 0;
const SLOT_IDLE = 1;
const SLOT_CLAIMING = 2;
const SLOT_BUSY = 3;

function readUleb(buf, st) {
  let r = 0;
  let sh = 0;
  for (;;) {
    const b = buf[st.p++];
    r |= (b & 0x7f) << sh;
    if ((b & 0x80) === 0) return r >>> 0;
    sh += 7;
  }
}

function parseMemoryImport(bytes) {
  if (bytes.length < 8) return null;
  const st = { p: 8 };
  const dec = new TextDecoder();
  while (st.p < bytes.length) {
    const id = bytes[st.p++];
    const len = readUleb(bytes, st);
    const end = st.p + len;
    if (id === 2) {
      const count = readUleb(bytes, st);
      for (let i = 0; i < count; i++) {
        const mlen = readUleb(bytes, st);
        const mod = dec.decode(bytes.subarray(st.p, st.p + mlen));
        st.p += mlen;
        const nlen = readUleb(bytes, st);
        const name = dec.decode(bytes.subarray(st.p, st.p + nlen));
        st.p += nlen;
        const kind = bytes[st.p++];
        if (kind === 0) {
          readUleb(bytes, st);
        } else if (kind === 1) {
          st.p++;
          const fl = readUleb(bytes, st);
          readUleb(bytes, st);
          if (fl & 1) readUleb(bytes, st);
        } else if (kind === 2) {
          const fl = readUleb(bytes, st);
          const initial = readUleb(bytes, st);
          const maximum = (fl & 1) ? readUleb(bytes, st) : undefined;
          const shared = (fl & 2) !== 0;
          if (mod === 'env' && name === 'memory') {
            return { initial, maximum, shared };
          }
        } else if (kind === 3) {
          st.p += 2;
        }
      }
      return null;
    }
    st.p = end;
  }
  return null;
}

function spawnNodeWorker(selfUrl, data, workers, errLabel) {
  const w = new Worker(selfUrl, { workerData: data });
  if (workers) {
    workers.add(w);
    w.on('exit', (code) => {
      workers.delete(w);
      if (code !== 0) {
        process.exit(code);
      }
    });
  } else {
    w.on('exit', (code) => {
      if (code !== 0) {
        process.exit(code);
      }
    });
  }
  w.on('error', (err) => {
    process.stderr.write(`wasm-run-threads: worker ${errLabel} error: ${err && err.stack ? err.stack : err}\n`);
    process.exit(1);
  });
  // Do not keep main thread alive past normal proc_exit; join handles synchronization.
  w.unref();
  return w;
}

function makeSpawn(mod, memory, poolBuf, args, env, preopens, workers, canCreatePool) {
  const pool = new Int32Array(poolBuf);
  const selfUrl = new URL(import.meta.url);
  return function threadSpawn(startArg) {
    const tid = Atomics.add(pool, HDR_TID, 1) + 1;
    const arg32 = startArg | 0;
    // Fast path: dispatch to an already-booted idle worker in the shared pool.
    const created = Math.min(Atomics.load(pool, HDR_CREATED), MAX_POOL);
    for (let s = 0; s < created; s++) {
      const base = HDR_SIZE + s * SLOT_STRIDE;
      if (Atomics.compareExchange(pool, base, SLOT_IDLE, SLOT_CLAIMING) === SLOT_IDLE) {
        Atomics.store(pool, base + 1, tid);
        Atomics.store(pool, base + 2, arg32);
        Atomics.store(pool, base, SLOT_BUSY);
        Atomics.notify(pool, base, 1);
        return tid;
      }
    }
    // Pool growth path: claim an uninitialized slot and boot a persistent worker.
    // Only the main thread and persistent pooled workers may own new pooled children so
    // an exiting one-shot worker never tears down a pooled worker owned by it.
    if (canCreatePool) {
      for (let s = 0; s < MAX_POOL; s++) {
        const base = HDR_SIZE + s * SLOT_STRIDE;
        if (Atomics.compareExchange(pool, base, SLOT_UNINIT, SLOT_CLAIMING) === SLOT_UNINIT) {
          Atomics.store(pool, base + 1, tid);
          Atomics.store(pool, base + 2, arg32);
          Atomics.store(pool, base, SLOT_BUSY);
          for (;;) {
            const cur = Atomics.load(pool, HDR_CREATED);
            if (cur > s) break;
            if (Atomics.compareExchange(pool, HDR_CREATED, cur, s + 1) === cur) break;
          }
          try {
            spawnNodeWorker(
              selfUrl,
              { isWorker: true, pooled: true, slot: s, poolBuf, mod, memory, args, env, preopens },
              workers,
              `slot#${s}`,
            );
            return tid;
          } catch {
            Atomics.store(pool, base, SLOT_UNINIT);
            return -1;
          }
        }
      }
    }
    // Overflow fallback: all pool slots are simultaneously busy (or caller is itself a one-shot worker).
    try {
      spawnNodeWorker(
        selfUrl,
        { isWorker: true, pooled: false, slot: -1, tid, startArg: arg32, poolBuf, mod, memory, args, env, preopens },
        workers,
        String(tid),
      );
      return tid;
    } catch {
      return -1;
    }
  };
}

if (!isMainThread) {
  const { pooled, slot, poolBuf, mod, memory, tid, startArg, args, env, preopens } = workerData;
  let currentTid = pooled ? 0 : tid;
  const wasi = new WASI({ version: 'preview1', args, env, preopens });
  const rawImport = { ...wasi.wasiImport };
  rawImport.proc_exit = (code) => {
    if (code !== 0) {
      if (process.env.SC_WASM_TRACE) {
        fs.writeSync(2, `wasm-run-threads: worker ${currentTid} proc_exit(${code})\n${new Error().stack}\n`);
      }
      process.kill(process.pid, 'SIGABRT');
    }
    process.exit(code);
  };
  const imports = {
    wasi_snapshot_preview1: rawImport,
    env: { memory },
    wasi: { 'thread-spawn': makeSpawn(mod, memory, poolBuf, args, env, preopens, null, pooled) },
  };
  try {
    const instance = new WebAssembly.Instance(mod, imports);
    // Bind WASI memory view once without invoking _start or _initialize.
    wasi.initialize({ exports: { memory } });
    if (!pooled) {
      currentTid = tid;
      instance.exports.wasi_thread_start(tid, startArg);
      process.exit(0);
    }
    const pool = new Int32Array(poolBuf);
    const base = HDR_SIZE + slot * SLOT_STRIDE;
    for (;;) {
      const st = Atomics.load(pool, base);
      if (st === SLOT_BUSY) {
        const taskTid = Atomics.load(pool, base + 1);
        const taskArg = Atomics.load(pool, base + 2);
        currentTid = taskTid;
        instance.exports.wasi_thread_start(taskTid, taskArg);
        currentTid = 0;
        Atomics.store(pool, base, SLOT_IDLE);
        continue;
      }
      if (st === SLOT_CLAIMING) {
        Atomics.wait(pool, base, SLOT_CLAIMING);
        continue;
      }
      Atomics.wait(pool, base, SLOT_IDLE);
    }
  } catch (err) {
    fs.writeSync(2, `wasm-run-threads: worker ${currentTid} trap: ${err && err.stack ? err.stack : err}\n`);
    process.kill(process.pid, 'SIGABRT');
  }
}

// Main thread CLI parsing.
const argv = process.argv.slice(2);
const preopens = {};
const env = {};
let argv0 = null;
let ncpu = null;
let i = 0;
let wasmPath = null;
const guestArgs = [];

while (i < argv.length) {
  const a = argv[i];
  if (a === '--') {
    i++;
    if (i < argv.length) {
      wasmPath = argv[i++];
      while (i < argv.length) guestArgs.push(argv[i++]);
    }
    break;
  } else if (a.startsWith('--dir=')) {
    const spec = a.slice(6);
    const eq = spec.indexOf('=');
    if (eq >= 0) {
      preopens[spec.slice(0, eq)] = spec.slice(eq + 1);
    } else {
      preopens[spec] = spec;
    }
    i++;
  } else if (a === '--dir' && i + 1 < argv.length) {
    const spec = argv[i + 1];
    const eq = spec.indexOf('=');
    if (eq >= 0) {
      preopens[spec.slice(0, eq)] = spec.slice(eq + 1);
    } else {
      preopens[spec] = spec;
    }
    i += 2;
  } else if (a === '--env' && i + 1 < argv.length) {
    const kv = argv[i + 1];
    const eq = kv.indexOf('=');
    if (eq >= 0) {
      env[kv.slice(0, eq)] = kv.slice(eq + 1);
    } else if (process.env[kv] !== undefined) {
      env[kv] = process.env[kv];
    }
    i += 2;
  } else if (a.startsWith('--env=')) {
    const kv = a.slice(6);
    const eq = kv.indexOf('=');
    if (eq >= 0) {
      env[kv.slice(0, eq)] = kv.slice(eq + 1);
    } else if (process.env[kv] !== undefined) {
      env[kv] = process.env[kv];
    }
    i++;
  } else if (a === '--argv0' && i + 1 < argv.length) {
    argv0 = argv[i + 1];
    i += 2;
  } else if (a.startsWith('--argv0=')) {
    argv0 = a.slice(8);
    i++;
  } else if (a === '--ncpu' && i + 1 < argv.length) {
    ncpu = argv[i + 1];
    i += 2;
  } else if (a.startsWith('--ncpu=')) {
    ncpu = a.slice(7);
    i++;
  } else {
    wasmPath = a;
    i++;
    while (i < argv.length) guestArgs.push(argv[i++]);
    break;
  }
}

if (!wasmPath) {
  process.stderr.write('usage: wasm-run-threads.mjs [--dir=DIR] [--env K=V] [--argv0 NAME] [--ncpu N] -- <module.wasm> [args...]\n');
  process.exit(2);
}

if (Object.keys(preopens).length === 0) {
  preopens['/'] = '/';
}
if (env.PWD === undefined) {
  env.PWD = process.cwd();
}
if (ncpu !== null) {
  env.SC_NCPU = String(ncpu);
} else if (env.SC_NCPU === undefined) {
  env.SC_NCPU = String(process.env.SC_NCPU || os.availableParallelism());
}

const args = [argv0 || wasmPath, ...guestArgs];
const bytes = fs.readFileSync(wasmPath);
const mod = new WebAssembly.Module(bytes);
const memSpec = parseMemoryImport(bytes);
const memory = memSpec ? new WebAssembly.Memory(memSpec) : null;
const poolBuf = new SharedArrayBuffer((HDR_SIZE + MAX_POOL * SLOT_STRIDE) * 4);
const workers = new Set();

const wasi = new WASI({ version: 'preview1', args, env, preopens, returnOnExit: true });
const imports = {
  wasi_snapshot_preview1: wasi.wasiImport,
};
if (memory) {
  imports.env = { memory };
}
const hasSpawn = WebAssembly.Module.imports(mod).some(
  (im) => im.module === 'wasi' && im.name === 'thread-spawn',
);
if (hasSpawn) {
  imports.wasi = {
    'thread-spawn': makeSpawn(mod, memory, poolBuf, args, env, preopens, workers, true),
  };
}

const instance = new WebAssembly.Instance(mod, imports);
const exitCode = wasi.start(instance);
process.exit(typeof exitCode === 'number' ? exitCode : 0);
