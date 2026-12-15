import { readFileSync } from 'node:fs';
import { dirname, resolve } from 'node:path';
import { createInterface } from 'node:readline';
import { parseArgs } from 'node:util';
import { Compiler } from './compiler.mjs';
import { Engine, Status, statusName } from './engine.mjs';

const usage = `Usage: node tools/forth-engine/run.mjs [options] FILE
       node tools/forth-engine/run.mjs [options] --text 'FORTH'
Use - as FILE for standard input.
  --config FILE       JSON word table, provider paths and resource bounds
  --registered        Use the private table and call initialize()
  --device CELLS      Link the @ and ! words to a fresh heap
  --dict MODE         Link word-max, assert, /mod and quot (signed or unsigned)
  --entry NAME        Start at a definition instead of the top level
  --push CELL         Push a signed or unsigned i32 (repeat, deepest first)
  --fuel N            At most N steps (default 1000000)
  --drive             Run without fuel, possibly forever
  --interactive       Keep the instance open for inspection and resumption
  --help              Show this help`;

function integer(token) {
  if (!/^-?\d+$/.test(token) || !Number.isSafeInteger(Number(token))) {
    throw new Error(`Expected a decimal integer, got ${JSON.stringify(token)}`);
  }
  return Number(token);
}

function report(vm, status, label = statusName(status), limit = 32) {
  console.log(JSON.stringify({ status: label, code: status, pc: vm.pc,
    depth: vm.depth, stack: vm.stack(limit), pending: vm.pending ?? undefined }));
}

function execute(vm, action, fuel) {
  try {
    const status = action === 'run' ? vm.run(fuel) : vm[action]();
    report(vm, status, status === Status.ok && action === 'run' ? 'paused' : statusName(status));
    return status === Status.halt ? 0 : status === Status.ok ? 2 : 1;
  } catch (err) {
    if (!(err instanceof WebAssembly.RuntimeError || err instanceof WebAssembly.Exception)) throw err;
    report(vm, null, err instanceof WebAssembly.RuntimeError ? 'trap' : 'throw');
    console.error(String(err));
    return 1;
  }
}

const commands = 'enter [NAME], at PC, push CELL, step, run [FUEL], drive, init, stack [N], words, quit\n' +
  'add FORTH appends, eval FORTH appends and runs, latest enters the last batch, retry resumes an append.\n' +
  'load FILE or text FORTH replaces the program and clears both stacks.';

async function consoleSession(vm, build, fuel) {
  const lines = createInterface({ input: process.stdin, output: process.stdout, prompt: 'engine> ' });
  console.error(commands);
  if (process.stdin.isTTY) lines.prompt();
  for await (const line of lines) {
    const [cmd] = line.trim().split(/\s+/, 1);
    const arg = line.trim().slice(cmd.length).trim() || undefined;
    try {
      if (arg && !['enter', 'at', 'push', 'run', 'stack', 'text', 'load', 'add', 'eval'].includes(cmd)) {
        throw new Error(commands);
      }
      switch (cmd) {
        case 'text': case 'load': {
          if (arg === undefined) throw new Error(commands);
          const text = cmd === 'text' ? arg : readFileSync(arg, 'utf8');
          report(vm, vm.load(await build.compile(text)));
          break;
        }
        case 'add': case 'eval': {
          if (arg === undefined) throw new Error(commands);
          if (vm.pending) throw new Error('Retry the incomplete extension or load a new program');
          const batch = await build.extend(vm.resident, arg);
          let status = vm.extend(batch);
          if (cmd === 'eval' && status === Status.ok) {
            status = vm.enter(batch.entry);
            if (status === Status.ok) {
              execute(vm, 'run', fuel);
              break;
            }
          }
          report(vm, status);
          break;
        }
        case 'retry': report(vm, vm.extend()); break;
        case 'latest': report(vm, vm.enter('')); break;
        case 'enter': report(vm, vm.enter(arg)); break;
        case 'at': report(vm, vm.enter(integer(arg))); break;
        case 'push': report(vm, vm.push(integer(arg))); break;
        case 'step': case 'drive': execute(vm, cmd); break;
        case 'run': execute(vm, cmd, arg === undefined ? fuel : integer(arg)); break;
        case 'init': report(vm, vm.initialize()); break;
        case 'words': console.log(JSON.stringify([...vm.dictionary])); break;
        case 'stack': report(vm, null, 'inspect', arg === undefined ? 32 : integer(arg)); break;
        case 'quit': lines.close(); return;
        case '': break;
        default: console.error(commands);
      }
    } catch (err) {
      console.error(String(err));
    }
    if (process.stdin.isTTY) lines.prompt();
  }
}

async function prepare(compiler, values, text) {
  const config = values.config ? JSON.parse(readFileSync(values.config, 'utf8')) : {};
  const { providers = {}, ...opts } = config;
  if (values.registered) opts.registered = true;
  const imports = Object.create(null);
  function link(provider) {
    opts.words = [...(opts.words ?? []), ...provider.words];
    imports[provider.words[0].moduleName] = new WebAssembly.Instance(provider.module);
  }
  if (values.device !== undefined) link(await compiler.device(integer(values.device)));
  if (values.dict !== undefined) link(await compiler.dict(values.dict));
  const build = await compiler.build(opts);
  const program = await build.compile(text);
  for (const [name, path] of Object.entries(providers)) {
    if (Object.hasOwn(imports, name)) throw new Error(`Provider name in use: ${name}`);
    const bytes = readFileSync(resolve(dirname(values.config), path));
    imports[name] = new WebAssembly.Instance(new WebAssembly.Module(bytes));
  }
  const vm = new Engine(build, imports);
  function check(status, operation) {
    if (status !== Status.ok) {
      report(vm, status);
      throw new Error(`${operation} failed: ${statusName(status)}`);
    }
  }
  check(vm.load(program), 'load');
  if (vm.registered) check(vm.initialize(), 'initialize');
  if (values.entry !== undefined) check(vm.enter(values.entry), 'enter');
  for (const input of values.push ?? []) check(vm.push(integer(input)), 'push');
  return { vm, build };
}

async function main() {
  const str = { type: 'string' }, flag = { type: 'boolean' };
  const { values, positionals } = parseArgs({ allowPositionals: true, options: {
    help: flag, text: str, config: str, entry: str, fuel: str, drive: flag, registered: flag,
    device: str, dict: str, interactive: flag, push: { ...str, multiple: true },
  } });
  if (values.help) { console.log(usage); return 0; }
  if (positionals.length + Number(values.text !== undefined) !== 1 ||
      (values.drive && values.fuel !== undefined) || (values.interactive && positionals[0] === '-')) {
    throw new Error(usage);
  }
  const text = values.text ?? readFileSync(positionals[0] === '-' ? 0 : positionals[0], 'utf8');
  const fuel = integer(values.fuel ?? '1000000');
  const compiler = new Compiler();
  try {
    const { vm, build } = await prepare(compiler, values, text);
    if (!values.interactive) await compiler.close();
    const result = execute(vm, values.drive ? 'drive' : 'run', fuel);
    if (!values.interactive) return result;
    await consoleSession(vm, build, fuel);
    return 0;
  } finally {
    await compiler.close();
  }
}

main().then(code => { process.exitCode = code; }).catch(err => {
  console.error(String(err));
  process.exitCode = 1;
});
