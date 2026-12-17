// One Lean process handles any number of module builds and text compilations.
import { spawn } from 'node:child_process';
import { createInterface } from 'node:readline';
import { fileURLToPath } from 'node:url';

function options({ words = [], bounds = {}, registered = false, maxPages = null, ...extra }) {
  if (Object.keys(extra).length) throw new Error(`Unknown engine option: ${Object.keys(extra)[0]}`);
  if (typeof registered !== 'boolean' || !Array.isArray(words) ||
      !bounds || typeof bounds !== 'object' || Array.isArray(bounds)) {
    throw new TypeError('Expected a registered flag, word array and bounds object');
  }
  for (const [name, n] of Object.entries(bounds)) {
    if (!['code', 'data', 'returns'].includes(name) || !Number.isSafeInteger(n) || n < 0) {
      throw new TypeError(`Invalid bound ${JSON.stringify(name)}`);
    }
  }
  if (maxPages !== null && (!Number.isInteger(maxPages) || maxPages < 1 || maxPages > 65536)) {
    throw new RangeError('maxPages must be between 1 and 65536');
  }
  // Snapshot and canonicalize the ordered import layout. Subsequent edits
  // by the caller must never silently change the meaning of an opcode.
  words = words.map(({ name, moduleName, exportName, sig: { inputs, outputs } }) => {
    if (![name, moduleName, exportName].every(x => typeof x === 'string') ||
        ![inputs, outputs].every(x => Number.isSafeInteger(x) && x >= 0)) {
      throw new TypeError('Expected string names and nonnegative word arities');
    }
    return { name, moduleName, exportName, sig: { inputs, outputs } };
  });
  return { words, bounds: { ...bounds }, registered, maxPages };
}

function wasm(data) {
  const bytes = Uint8Array.from(data);
  return { module: new WebAssembly.Module(bytes), bytes };
}

function pairs(xs) {
  for (const pair of xs) Object.freeze(pair);
  return Object.freeze(xs);
}

export class Compiler {
  #process;
  #pending = [];
  #error;
  #exited;

  constructor() {
    this.#process = spawn('lake', ['env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true',
      '--run', 'tools/forth-engine/Main.lean'], {
      cwd: fileURLToPath(new URL('../../', import.meta.url)),
      stdio: ['pipe', 'pipe', 'inherit'],
    });
    const child = this.#process;
    child.on('error', err => this.#fail(err));
    child.stdin.on('error', err => this.#fail(err));
    this.#exited = new Promise(resolve => child.once('close', (code, signal) => {
      this.#fail(new Error(`Lean compiler exited (${signal ?? code})`));
      resolve();
    }));
    const lines = createInterface({ input: child.stdout });
    lines.on('line', line => {
      try {
        const reply = JSON.parse(line);
        if (!('ok' in reply || 'error' in reply)) throw new Error();
        const next = this.#pending.shift();
        if ('ok' in reply) next.resolve(reply.ok);
        else next.reject(new Error(reply.error));
      } catch {
        this.#fail(new Error(`Unexpected compiler output: ${line.slice(0, 400)}`));
      }
    });
  }

  #fail(error) {
    this.#error ??= error;
    for (const item of this.#pending.splice(0)) item.reject(this.#error);
    this.#process.stdin.end();
  }

  #request(request) {
    if (this.#error) throw this.#error;
    if (this.#process.stdin.writableEnded) throw new Error('Compiler is closed');
    const line = JSON.stringify(request) + '\n';
    return new Promise((resolve, reject) => {
      this.#pending.push({ resolve, reject });
      this.#process.stdin.write(line);
    });
  }

  /** Compile new resident data for an existing layout without emitting Wasm. */
  async compile(text, config = {}) {
    if (typeof text !== 'string') throw new TypeError('Expected Forth text');
    const opts = options(config);
    const { entry, code, directory } = await this.#request({ ...opts, action: 'compile', text });
    return Object.freeze({ entry, code: pairs(code), directory: pairs(directory),
      layout: JSON.stringify(opts.words) });
  }

  /** Read a batch in the existing dictionary. Only the suffix crosses back from Lean. */
  async #extend(opts, base, text) {
    if (typeof text !== 'string') throw new TypeError('Expected Forth text');
    if (!base || base.layout !== JSON.stringify(opts.words)) throw new Error('Incompatible resident');
    const { entry, delta, directory } = await this.#request({ ...opts, action: 'extend', base, text });
    if (entry !== base.code.length) throw new Error('Unexpected extension address');
    const resident = Object.freeze({ entry: base.entry, layout: base.layout,
      code: Object.freeze(base.code.concat(pairs(delta))), directory: pairs(directory) });
    return Object.freeze({ base, delta, entry, resident });
  }

  /** Build once per import layout and resource policy. Instances outlive the compiler. */
  async build(config = {}) {
    const opts = options(config);
    const core = wasm(await this.#request({ ...opts, action: 'emit' }));
    return Object.freeze({
      ...core,
      layout: JSON.stringify(opts.words),
      compile: text => this.compile(text, opts),
      extend: (base, text) => this.#extend(opts, base, text),
    });
  }

  async #provider(request) {
    const { bytes, words } = await this.#request(request);
    return { ...wasm(bytes), words };
  }

  async device(cells = 16384) {
    if (!Number.isSafeInteger(cells) || cells < 0) throw new RangeError('Invalid heap cell count');
    return this.#provider({ action: 'device', cells });
  }

  async dict(mode = 'signed') {
    if (!['signed', 'unsigned'].includes(mode)) throw new Error('Expected signed or unsigned');
    return this.#provider({ action: 'dict', signed: mode === 'signed' });
  }

  close() {
    if (!this.#process.stdin.writableEnded) this.#process.stdin.end();
    return this.#exited;
  }
}
