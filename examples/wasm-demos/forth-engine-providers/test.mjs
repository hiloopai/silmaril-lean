import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';

const client = new WebAssembly.Module(readFileSync(process.argv[2]));

function load(name) {
  const provider = new WebAssembly.Module(readFileSync(new URL(name + '.wasm', import.meta.url)));
  assert.deepEqual(WebAssembly.Module.imports(provider), []);
  const dict = new WebAssembly.Instance(provider).exports;
  assert.throws(() => new WebAssembly.Instance(client, { dict: { ...dict, divmod: dict.quot } }),
    WebAssembly.LinkError);
  return new WebAssembly.Instance(client, { dict }).exports;
}

const signed = load('signed');
const unsigned = load('unsigned');
const min = -2147483648;
assert.equal(signed['word-max'](), 2147483647);
assert.equal(unsigned['word-max'](), -1); // All bits set.
assert.deepEqual(signed['/mod'](-13, 5), [-3, -2]);
assert.deepEqual(unsigned['/mod'](-13, 5), [3, 858993456]);
for (const exports of [signed, unsigned]) {
  assert.throws(() => exports.assert(0), WebAssembly.RuntimeError);
  assert.equal(exports.assert(-1), undefined);
  assert.equal(exports.assert(1), undefined);
}

let checks = 0;
const i32 = n => Number(BigInt.asIntN(32, n));
function check(x, y) {
  for (const exports of [signed, unsigned]) {
    if (y === 0 || (exports === signed && x === min && y === -1)) {
      assert.throws(() => exports['/mod'](x, y), WebAssembly.RuntimeError);
      assert.throws(() => exports.quot(x, y), WebAssembly.RuntimeError);
    } else {
      const a = BigInt(exports === signed ? x : x >>> 0);
      const b = BigInt(exports === signed ? y : y >>> 0);
      assert.deepEqual(exports['/mod'](x, y), [i32(a % b), i32(a / b)]);
      assert.equal(exports.quot(x, y), i32(a / b));
    }
    checks += 2;
  }
}

const edges = [min, min + 1, -13, -7, -1, 0, 1, 2, 3, 5, 13, 2147483647];
for (const x of edges) for (const y of edges) check(x, y);

let seed = 101;
function random32() {
  seed ^= seed << 13;
  seed ^= seed >>> 17;
  seed ^= seed << 5;
  return seed;
}
for (let n = 0; n < 4096; n++) check(random32(), random32());
console.log(`Passed ${checks} linked division checks, assertion traps and wrong import type tests.`);
