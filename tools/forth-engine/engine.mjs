// Core ABI for the resident Forth engine. All execution happens in Wasm.
export const Status = Object.freeze({
  ok: 0, halt: 1, badPC: -1, badOp: -2, underflow: -3, dataLimit: -4,
  returnLimit: -5, codeLimit: -6, allocation: -7, unavailable: -8,
  divZero: -9, divOverflow: -10,
});

export function statusName(code) {
  return Object.keys(Status).find(key => Status[key] === code) ?? `unexpected(${code})`;
}

function cell(value, min = -0x80000000) {
  if (!Number.isInteger(value) || value < min || value > 0xffffffff) {
    throw new RangeError(`Expected an integer in [${min}, 4294967295], got ${value}`);
  }
  return value;
}

// Lean Char.toLower folds ASCII A-Z only.
const key = name => name.replace(/[A-Z]/g, c => c.toLowerCase());

/** A private Core instance. Provider instances may be shared explicitly. */
export class Engine {
  #vm;
  #layout;
  #directory = new Map();
  #busy = false;

  constructor(build, providers = {}) {
    const imports = Object.create(null);
    for (const { module: name } of WebAssembly.Module.imports(build.module)) {
      if (!Object.hasOwn(providers, name) || !(providers[name] instanceof WebAssembly.Instance)) {
        throw new TypeError(`Missing Wasm provider ${JSON.stringify(name)}`);
      }
      imports[name] = providers[name].exports;
    }
    // WebAssembly checks the signatures of the actual Wasm function exports.
    this.#vm = new WebAssembly.Instance(build.module, imports).exports;
    this.#layout = build.layout;
  }

  #call(name, ...args) {
    if (this.#busy) throw new Error('Cannot reenter an active engine');
    this.#busy = true;
    try {
      return this.#vm[name](...args);
    } finally {
      this.#busy = false;
    }
  }

  get registered() { return typeof this.#vm.initialize === 'function'; }
  get pc() { return this.#call('pc') >>> 0; }
  get depth() { return this.#call('depth') >>> 0; }
  get dictionary() { return new Map(this.#directory); }

  /** Registered instances start with empty slots. Loading code never initializes them. */
  initialize() {
    if (!this.registered) throw new Error('This engine uses direct imports');
    return this.#call('initialize');
  }

  reset() {
    const status = this.#call('reset');
    if (status === Status.ok) this.#directory.clear();
    return status;
  }

  append(op, immediate = 0) { return this.#call('append', cell(op), cell(immediate)); }
  push(value) { return this.#call('push', cell(value)); }
  step() { return this.#call('step'); }
  run(fuel) { return this.#call('run', cell(fuel, 0)); }
  drive() { return this.#call('drive'); }

  /** Return an unsigned cell or null. Even 0xffffffff is a valid cell. */
  peek(i = 0) {
    const bits = this.#call('peek', cell(i, 0));
    return bits === -1n ? null : Number(bits);
  }

  /** Inspect signed cells in top-first order. */
  stack(limit = this.depth) {
    const n = Math.min(cell(limit, 0), this.depth);
    return Array.from({ length: n }, (_, i) => this.peek(i) | 0);
  }

  /** Keep code and data, discard return frames on success. */
  enter(target = 0) {
    if (typeof target === 'string') {
      const pc = this.#directory.get(key(target));
      if (pc === undefined) throw new Error(`Unknown resident word ${JSON.stringify(target)}`);
      target = pc;
    }
    return this.#call('enter', cell(target, 0));
  }

  /** Install compiler output. A failed append leaves exactly the installed prefix. */
  load(program) {
    if (program.layout !== this.#layout) throw new Error('Incompatible builtin word table');
    const directory = new Map(program.directory);
    let status = this.reset();
    if (status !== Status.ok) return status;
    for (const [op, immediate] of program.code) {
      status = this.append(op, immediate);
      if (status !== Status.ok) return status;
    }
    this.#directory = directory;
    return this.enter(program.entry);
  }
}
