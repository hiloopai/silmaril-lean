import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { Compiler } from '../../../tools/forth-engine/compiler.mjs';
import { Engine, Status as S } from '../../../tools/forth-engine/engine.mjs';

const demo = 'examples/wasm-demos/forth-engine';
const read = file => readFileSync(new URL(file, import.meta.url), 'utf8');
const ok = status => assert.equal(status, S.ok);
const halt = (vm, stack) => {
  assert.equal(vm.drive(), S.halt);
  assert.deepEqual(vm.stack(), stack);
};

async function reference(c) {
  const { bounds, slices, cases } = JSON.parse(execFileSync('lake',
    ['env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true',
      '--run', demo + '/Reference.lean'], { encoding: 'utf8' }));
  const vm = new Engine(await c.build({ bounds }));
  for (const { code, stack, expected } of cases) {
    ok(vm.reset());
    for (const [op, imm] of code) ok(vm.append(op, imm));
    for (const x of [...stack].reverse()) ok(vm.push(x));
    for (const [i, fuel] of slices.entries()) {
      assert.deepEqual([vm.run(fuel), vm.pc, vm.stack()], expected[i],
        JSON.stringify({ op: code[0], stack, slice: i }));
    }
  }
  console.log(`Machine.run matched ${cases.length} cases × ${slices.length} slices`);
}

async function resident(c) {
  const build = await c.build();
  const vm = new Engine(build);
  const gcd = await build.compile(read('gcd.fth'));
  ok(vm.load(gcd));
  ok(vm.run(0));
  assert.equal(vm.pc, 0);
  ok(vm.run(3)); // Paused inside gcd with a live return frame.
  assert.equal(vm.pc, vm.dictionary.get('gcd'));
  assert.equal(vm.enter(0xffffffff), S.badPC);
  halt(vm, [21]);
  assert.equal(vm.pc, 3);
  ok(vm.enter('GCD'));
  ok(vm.push(35));
  halt(vm, [7]);

  const restored = Object.freeze(JSON.parse(JSON.stringify(gcd)));
  const second = new Engine({ module: new WebAssembly.Module(build.bytes), layout: build.layout });
  ok(second.load(restored));
  restored.code[0][1] = 0;
  assert.equal(second.resident.code[0][1], 1071);
  halt(second, [21]);
  assert.deepEqual(vm.stack(), [7]);
  ok(vm.load(await build.compile(': w 1 ; : first w ; : W 2 ; first w')));
  halt(vm, [2, 1]);
  ok(vm.enter('W'));
  halt(vm, [2, 2, 1]);
  assert.throws(() => vm.enter('gcd'), /Unknown resident/);
  assert.throws(() => vm.initialize(), /direct imports/);

  await assert.rejects(build.compile('if 1'), /missingEnd/);
  await assert.rejects(build.compile('unknown-word'), /unknown/);
  await assert.rejects(c.build({ bounds: { code: 2 ** 28 } }), /slot limit/);
  await assert.rejects(c.build({ bounds: { return: 1 } }), /Invalid bound/);
  await assert.rejects(c.build({ maxPages: 0 }), /maxPages/);
  for (const value of [NaN, 1.25, -2147483649, 4294967296, '12']) {
    assert.throws(() => vm.push(value), RangeError);
  }
  assert.throws(() => vm.run(-1), RangeError);

  ok(vm.load(await build.compile('-19 3 / -19 3 mod -2147483648 -1 mod')));
  halt(vm, [0, -1, -6]);
  ok(vm.load(await build.compile('-2147483648 -1 /')));
  assert.equal(vm.drive(), S.divOverflow);
  assert.equal(vm.pc, 2);
  assert.deepEqual(vm.stack(), [-1, -2147483648]);
  assert.equal(vm.peek(), 0xffffffff);
  assert.equal(vm.peek(2), null);
  ok(vm.load(await build.compile('18 0 / : fix drop 3 ;')));
  assert.equal(vm.drive(), S.divZero);
  const failing = vm.pc;
  assert.equal(vm.run(10), S.divZero);
  assert.deepEqual(vm.stack(), [0, 18]);
  ok(vm.enter('fix'));
  halt(vm, [3, 18]);
  ok(vm.enter(failing));
  halt(vm, [6]);

  // Force return-stack growth without a large code image or data stack.
  ok(vm.load(await build.compile(': down dup if 1 - recurse 1 + then ; 20000 down')));
  ok(vm.run(80000));
  halt(vm, [20000]);

  // Exercise the text compiler, the loader and all 100,000 distinct data cells.
  const n = 100000;
  const program = await build.compile(Array.from({ length: n }, (_, i) => i).join(' '));
  assert.equal(program.code.length, n + 1);
  ok(vm.load(program));
  ok(vm.run(n));
  assert.equal(vm.pc, n);
  assert.equal(vm.depth, n);
  assert.equal(vm.step(), S.halt);
  for (let i = 0; i < n; i++) assert.equal(vm.peek(i), n - 1 - i);
  const suffix = await build.extend(vm.resident, '2 +');
  assert.equal(suffix.entry, n + 1);
  ok(vm.extend(suffix));
  ok(vm.enter(suffix.entry));
  assert.equal(vm.drive(), S.halt);
  assert.equal(vm.depth, n);
  assert.equal(vm.peek(), n + 1);
  console.log('Resident reuse, signed arithmetic, 20,000 recursive calls and 100,001 instructions passed');
}

async function limits(c) {
  const tiny = await c.build({ bounds: { code: 3, data: 1, returns: 1 } });
  const vm = new Engine(tiny);
  await assert.rejects(tiny.compile('1 2 3'), /codeSize/);
  ok(vm.load(await tiny.compile('1 dup')));
  assert.equal(vm.append(0), S.codeLimit);
  assert.equal(vm.drive(), S.dataLimit);
  assert.equal(vm.pc, 1);
  assert.deepEqual(vm.stack(), [1]);
  assert.equal(vm.push(2), S.dataLimit);
  ok(vm.reset());
  ok(vm.append(13, 0)); // self call
  ok(vm.append(14));    // return
  assert.equal(vm.drive(), S.returnLimit);
  ok(vm.enter(1));      // clears the saved return
  assert.equal(vm.step(), S.halt);

  const single = await c.build({ maxPages: 1 });
  const capped = new Engine(single);
  assert.equal(capped.load(await single.compile('0 '.repeat(4095))), S.allocation);
  assert.equal(capped.dictionary.size, 0);
  ok(capped.enter(4094));
  assert.equal(capped.enter(4095), S.badPC);
  ok(capped.load(await single.compile('dup : shrink drop ;')));
  for (let i = 0; i < 4095; i++) ok(capped.push(i));
  assert.equal(capped.push(9), S.allocation);
  assert.equal(capped.step(), S.allocation);
  assert.equal(capped.depth, 4095);
  assert.equal(capped.pc, 0);
  assert.equal(capped.peek(), 4094);
  ok(capped.enter('shrink'));
  assert.equal(capped.drive(), S.halt);
  ok(capped.enter());
  ok(capped.step());
  assert.equal(capped.depth, 4095);
  assert.deepEqual(capped.stack(2), [4093, 4093]);
  ok(capped.reset());
  ok(capped.append(13, 0));
  ok(capped.run(4095));
  assert.equal(capped.step(), S.allocation);
  ok(capped.load(await single.compile('begin 1 again')));
  assert.equal(capped.drive(), S.allocation);
  assert.equal(capped.depth, 4095);
  assert.equal(capped.pc, 0);
  console.log('Logical limits and one-page allocation refusal on code, data and returns passed');
}

async function extension(c) {
  const dict = await c.dict();
  const build = await c.build({ words: dict.words, registered: true, bounds: { code: 30 } });
  const vm = new Engine(build, { dict: new WebAssembly.Instance(dict.module) });
  ok(vm.initialize());
  ok(vm.load(await build.compile(': inc 1 + ; : twice inc inc ; 4 twice')));
  ok(vm.run(3)); // Two return addresses point into the old code.
  const inc = vm.pc, old = vm.resident;
  assert.equal(inc, vm.dictionary.get('inc'));
  await assert.rejects(build.extend(old, '1 '.repeat(29)), /codeSize/);
  await assert.rejects(build.extend(old, 'else'), /unexpected/);
  const next = await build.extend(old, ': inc inc 9 + ; : mix twice inc ; mix 7 /mod');
  assert.equal(next.entry, old.code.length);
  ok(vm.extend(next));
  assert.equal(vm.pc, inc);
  assert.notEqual(vm.dictionary.get('inc'), inc);
  assert.equal(vm.resident, next.resident);
  assert.throws(() => vm.extend(next), /current resident/);
  halt(vm, [6]); // Both calls in twice still use the original inc.
  ok(vm.enter(next.entry));
  halt(vm, [2, 4]);
  ok(vm.extend(await build.extend(vm.resident, 'inc')));
  ok(vm.enter(''));
  halt(vm, [12, 4]);

  const single = await c.build({ maxPages: 1 });
  await assert.rejects(single.extend(old, 'inc'), /Incompatible/);
  const capped = new Engine(single);
  const base = await single.compile(': f 11 ; f');
  ok(capped.load(base));
  ok(capped.run(1));
  const big = await single.extend(base, ': later 7 ; ' + '0 '.repeat(4095));
  const small = await single.extend(base, 'f');
  assert.equal(capped.extend(big), S.allocation);
  const prefix = { installed: 4095 - base.code.length, total: big.delta.length };
  assert.deepEqual(capped.pending, prefix);
  assert.equal(capped.resident, base);
  assert(!capped.dictionary.has('later'));
  assert.throws(() => capped.enter(big.entry), /Incomplete/);
  assert.throws(() => capped.extend(small), /Incomplete/);
  assert.throws(() => capped.append(0), /Incomplete/);
  assert.equal(capped.extend(), S.allocation);
  assert.deepEqual(capped.pending, prefix);
  halt(capped, [11]);
  ok(capped.load(base));
  assert.equal(capped.pending, null);
  assert.throws(() => capped.extend(), /No pending/);
  ok(capped.extend(small));
  ok(capped.enter(small.entry));
  halt(capped, [11]);
  ok(capped.append(0));
  assert.equal(capped.resident, null);
  console.log('Dictionary extension preserved suspended returns, early binding and partial append counts');
}

async function providers(c) {
  const signed = await c.dict('signed');
  const unsigned = await c.dict('unsigned');
  const heap = await c.device(20001);
  const { words: [tick], providers: { clock: path } } = JSON.parse(read('counter.json'));
  const counter = new WebAssembly.Module(readFileSync(new URL(path, import.meta.url)));
  const words = [tick, ...signed.words, ...heap.words];
  await assert.rejects(c.build({ words: [...words, tick] }), /duplicateName/);
  await assert.rejects(c.compile('', { words: [{ ...tick, name: 'THEN' }] }), /reservedName/);
  await assert.rejects(c.device(2 ** 30 + 1), /capacity/);

  for (const registered of [false, true]) {
    const build = await c.build({ words, registered });
    const imports = {
      clock: new WebAssembly.Instance(counter),
      dict: new WebAssembly.Instance(signed.module),
      device: new WebAssembly.Instance(heap.module),
    };
    assert(WebAssembly.Module.exports(build.module).every(e => e.kind === 'function'));
    assert.throws(() => new Engine(build), /Missing Wasm provider/);
    const vm = new Engine(build, imports);
    ok(vm.load(await build.compile('tick')));
    const calls = imports.clock.exports.calls;
    if (registered) {
      assert.equal(vm.step(), S.unavailable);
      ok(vm.initialize());
      ok(vm.initialize());
    }
    assert.equal(vm.step(), S.underflow);
    assert.equal(calls.value, 0);
    ok(vm.push(0));
    assert.throws(() => vm.drive(), WebAssembly.RuntimeError);
    assert.equal(calls.value, 1); // The provider's own mutation survives its trap.
    assert.equal(vm.pc, 0);
    assert.deepEqual(vm.stack(), [0]);
    ok(vm.push(9));
    halt(vm, [11, 0]);
    assert.equal(calls.value, 2);

    ok(vm.load(await build.compile('word-max assert -19 3 /mod 7 2 quot')));
    halt(vm, [3, -6, -1]);
    const probe = await build.compile('word-max -1 2 /mod');
    ok(vm.load(probe));
    halt(vm, [0, -1, 2147483647]);
    const other = new Engine(build, { ...imports, dict: new WebAssembly.Instance(unsigned.module) });
    if (registered) ok(other.initialize());
    ok(other.load(probe));
    halt(other, [2147483647, 1, -1]);
    assert.throws(() => vm.load({ ...probe, layout: '[]' }), /Incompatible/);
    assert.deepEqual(vm.stack(), [0, -1, 2147483647]);

    ok(vm.load(await build.compile('18 0 /mod')));
    assert.throws(() => vm.drive(), WebAssembly.RuntimeError);
    assert.deepEqual(vm.stack(), [0, 18]);
    assert.equal(vm.pc, 2);

    ok(vm.load(await build.compile('42 20000 ! 7 20001 !')));
    assert.throws(() => vm.run(100), WebAssembly.RuntimeError);
    assert.equal(vm.pc, 5);
    assert.deepEqual(vm.stack(), [20001, 7]);
    ok(vm.load(await build.compile('20000 @')));
    halt(vm, [42]);

    ok(vm.load(await build.compile(read('device/sieve.fth'))));
    halt(vm, [2262]);
    ok(vm.enter('sieve'));
    ok(vm.run(20000));
    halt(vm, [2262, 2262]);
    // Check the entire two-page heap independently by trial division.
    for (let n = 0; n <= 20000; n++) {
      let prime = n >= 2;
      for (let d = 2; prime && d * d <= n; d++) prime = n % d !== 0;
      assert.equal(imports.device.exports.fetch(n), prime ? 0 : 1);
    }
  }

  const imports = { dict: new WebAssembly.Instance(signed.module) };
  const wrong = { ...signed.words[0], sig: { inputs: 1, outputs: 1 } };
  const badType = await c.build({ words: [wrong] });
  assert.throws(() => new Engine(badType, imports), WebAssembly.LinkError);

  const bounded = await c.build({ words: signed.words, bounds: { data: 1 } });
  const small = new Engine(bounded, imports);
  ok(small.load(await bounded.compile('42 word-max')));
  assert.equal(small.drive(), S.dataLimit);
  assert.equal(small.pc, 1);
  assert.deepEqual(small.stack(), [42]);
  const onePage = await c.build({ words: signed.words, maxPages: 1 });
  const capped = new Engine(onePage, imports);
  ok(capped.load(await onePage.compile('begin word-max again')));
  assert.equal(capped.drive(), S.allocation);
  assert.equal(capped.depth, 4095);
  assert.equal(capped.pc, 0);

  // Distinct import pairs and provider instances make wrong index selection visible.
  const many = Array.from({ length: 19 }, (_, i) => ({ ...tick, name: 't' + i, moduleName: 'm' + i }));
  const build = await c.build({ words: many, registered: true });
  const clocks = Object.fromEntries(many.map(w => [w.moduleName, new WebAssembly.Instance(counter)]));
  const vm = new Engine(build, clocks);
  ok(vm.initialize());
  ok(vm.load(await build.compile('1 t0 t9 t18 t9')));
  halt(vm, [6]);
  for (const [i, w] of many.entries()) {
    assert.equal(clocks[w.moduleName].exports.calls.value, i === 9 ? 2 : i === 0 || i === 18 ? 1 : 0);
  }
  console.log('Real providers passed in both linking modes, including mixed arities, traps and retry');
  console.log('Repeated sieve counted 2,262 primes and matched all 20,001 device cells in both modes');
}

// Link the run export of one emitted Core interpreter as a word of another.
// A callback in the inner instance attempts reentry and raises a tagged exception.
async function nested(c) {
  const words = [{ name: 'child', moduleName: 'child', exportName: 'run',
    sig: { inputs: 1, outputs: 1 } }];
  const build = await c.build({ words });
  const tag = new WebAssembly.Tag({ parameters: ['i32'] });
  const exception = new WebAssembly.Exception(tag, [42]);
  let fail = true;
  const child = new WebAssembly.Instance(build.module, { child: { run: x => {
    assert.throws(() => vm.reset(), /reenter/);
    if (fail) throw exception;
    return x + 1;
  } } });
  const vm = new Engine(build, { child });
  for (const pair of (await build.compile('6 child')).code) ok(child.exports.append(...pair));
  ok(vm.load(await build.compile('10 child')));
  assert.throws(() => vm.run(100), e => e === exception && e.getArg(tag, 0) === 42);
  assert.equal(vm.pc, 1);
  assert.deepEqual(vm.stack(), [10]);
  assert.equal(child.exports.pc(), 1);
  assert.equal(child.exports.peek(0), 6n);
  fail = false;
  halt(vm, [S.halt]);
  assert.equal(child.exports.peek(0), 7n);
  console.log('Interpreters linked as words passed reentry rejection, tagged exception and retry');
}

function cli(args, code, input) {
  const run = spawnSync(process.execPath, ['tools/forth-engine/run.mjs', ...args],
    { encoding: 'utf8', input });
  assert.equal(run.status, code, run.stderr);
  return run.stdout.trim().split('\n').map(s => JSON.parse(s));
}

const compiler = new Compiler();
try {
  await reference(compiler);
  await resident(compiler);
  await limits(compiler);
  await extension(compiler);
  await providers(compiler);
  await nested(compiler);
} finally {
  await compiler.close();
}

assert.deepEqual(cli(['--fuel', '1', '-'], 2, '3 5 +')[0],
  { status: 'paused', code: 0, pc: 1, depth: 1, stack: [3] });
assert.equal(cli(['--text', '1 0 /'], 1)[0].status, 'divZero');
assert.equal(cli(['--config', demo + '/counter.json', '--text', '0 tick'], 1)[0].status, 'trap');
const dialogue = cli(['--interactive', '--fuel', '0', demo + '/gcd.fth'],
  0, 'run 1000\ntext missing-word\nenter GCD\npush 35\ndrive\ntext 5 6 *\ndrive\nquit\n');
assert.deepEqual(dialogue.at(-3).stack, [7]);
assert.deepEqual(dialogue.at(-1).stack, [30]);
const batches = cli(['--interactive', '--text', ': sq dup * ; 5'],
  0, 'add sq\nlatest\nrun\neval 2 +\nquit\n');
assert.deepEqual(batches.map(r => r.stack), [[5], [5], [5], [25], [27]]);
console.log('File, stdin, provider configuration, pause and interactive resumption passed');
