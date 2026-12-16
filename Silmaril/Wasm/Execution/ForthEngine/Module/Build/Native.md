# Native WebAssembly regression

Run this block in a shell at the repository root with Lake and Node.js.
It writes five engines and the signed Core dictionary to a new temporary
directory. The first two engines link to that dictionary. Only the
48-import dispatch test uses JavaScript providers.

The test checks Core behavior in V8 independently of the Lean evaluator.
It includes two forms of recovery. A provider trap skips writeback and
allows a new call on the Core instance. A refused allocation leaves
the failing instruction's PC and depth unchanged. The one-page cap
makes that failure reproducible without exhausting the host.

```sh
set -eu
dir=$(mktemp -d)
lake build --wfail +Silmaril.Wasm.Execution.ForthEngine.Module.Build.Defs \
  +Silmaril.Wasm.Execution.ForthEngine.Providers.Defs \
  +Silmaril.Wasm.Execution.ForthEngine.Providers.Bytes
cat > "$dir/Emit.lean" <<'LEAN'
import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Defs
import Silmaril.Wasm.Execution.ForthEngine.Providers.Defs
import Silmaril.Wasm.Execution.ForthEngine.Providers.Bytes

open Silmaril.Wasm.Execution.ForthEngine

def main (args : List String) : IO Unit := do
  let out := args.headD "."
  for (name, b, ws, reg, pages) in [
    ("direct", Bounds.growing, Providers.table, false, none),
    ("registered", Bounds.growing, Providers.table, true, none),
    ("one-page", Bounds.growing, [], false, some 1),
    ("small", (⟨3, 2, 1⟩ : Bounds), [], true, none),
    ("many", Bounds.growing, (List.range 48).map (fun i =>
      (⟨s!"f{i}", "ops", s!"f{i}", ⟨1, 1⟩⟩ : Words.Descriptor)), true, some 3)] do
    match Module.emit b ws reg pages with
    | .ok bytes =>
      IO.FS.writeBinFile (out ++ "/" ++ name ++ ".wasm") bytes
      IO.println s!"{name} {bytes.size} bytes"
    | .error e => throw (IO.userError s!"{name} {e}")
  IO.FS.writeBinFile (out ++ "/words.wasm") (Providers.bytes .signed)
LEAN
lake env lean --run "$dir/Emit.lean" "$dir"
cat > "$dir/test.cjs" <<'JS'
const fs = require("node:fs");
const assert = require("node:assert/strict");
const eq = assert.equal;
function instance(name, imports = {}) {
  const bytes = fs.readFileSync(__dirname + "/" + name + ".wasm");
  assert.ok(WebAssembly.validate(bytes));
  const m = new WebAssembly.Module(bytes);
  for (const entry of [...WebAssembly.Module.imports(m), ...WebAssembly.Module.exports(m)])
    eq(entry.kind, "function");
  return new WebAssembly.Instance(m, imports).exports;
}
const dict = instance("words");
assert.throws(() => instance("registered", {dict: {}}), WebAssembly.LinkError);
for (const mode of ["direct", "registered"]) {
  const e = instance(mode, {dict});
  eq(e.run(0), 0); eq(e.step(), -1); eq(e.peek(0), -1n);
  // Forth /mod: deepest argument first, quotient on top of remainder.
  eq(e.append(15, 2), 0); eq(e.append(0, 0), 0);
  if (mode === "registered") {
    eq(e.step(), -8); eq(e.pc(), 0); eq(e.initialize(), 0);
  }
  eq(e.step(), -3);
  for (let i = 1; i <= 3000; ++i) {
    eq(e.enter(0), 0); eq(e.push(-7*i-1), 0); eq(e.push(7), 0);
    if (mode === "registered") eq(e.initialize(), 0);
    eq(e.run(1), 0); eq(e.pc(), 1); eq(e.drive(), 1); eq(e.depth(), 2*i);
    eq(e.peek(0), 4294967296n - BigInt(i)); eq(e.peek(1), 4294967295n);
  }
  eq(e.peek(5999), 4294967295n); eq(e.peek(6000), -1n);
  eq(e.enter(0), 0); eq(e.push(0), 0);
  assert.throws(() => e.drive(), WebAssembly.RuntimeError);
  eq(e.pc(), 0); eq(e.depth(), 6001);
  eq(e.reset(), 0); eq(e.append(15, 0), 0); eq(e.step(), 0); eq(e.peek(0), 2147483647n);
  eq(e.reset(), 0);
  // Recursive sum(n): dup if dup 1 - recurse + then ;
  const sum = [[2,0], [12,7], [2,0], [1,1], [7,0], [13,0], [6,0], [14,0]];
  for (const [op, x] of sum) eq(e.append(op, x), 0);
  for (const n of [0,10000,4]) {
    eq(e.enter(0), 0); eq(e.push(n), 0); eq(e.drive(), 1); eq(e.peek(0),BigInt(n * (n + 1) / 2));
  }
  eq(e.reset(), 0);
  for (let i = 0; i < 12000; ++i) eq(e.append(1,i), 0);
  eq(e.append(0,0), 0); eq(e.drive(), 1); eq(e.depth(), 12000); eq(e.peek(0), 11999n);
}
{
  const e = instance("one-page");
  // Unlimited loop with a two-instruction program. Stop only when
  // memory.grow fails due to the physical maximum at the 4096th push.
  eq(e.append(1,42), 0); eq(e.append(11,0), 0);
  eq(e.drive(), -7); eq(e.depth(),4095); eq(e.pc(), 0); eq(e.peek(0),42n);
  eq(e.push(7), -7); eq(e.append(3,0), 0); eq(e.enter(2), 0); eq(e.step(), 0);
  eq(e.enter(0), 0); eq(e.step(), 0); eq(e.depth(),4095);
}
{
  const e = instance("small");
  eq(e.initialize(), 0); eq(e.push(1), 0); eq(e.push(2), 0); eq(e.push(3), -4);
  eq(e.append(13,0), 0); eq(e.append(0,0), 0); eq(e.append(99,0), 0); eq(e.append(0,0), -6);
  eq(e.drive(), -5); eq(e.enter(2), 0); eq(e.step(), -2);
  eq(e.enter(1), 0); eq(e.drive(), 1);
}
{
  const ops = {};
  for (let i = 0; i < 48; ++i) ops["f" + i] = x => x + i;
  const e = instance("many",{ops});
  for (let i = 0; i < 48; ++i) eq(e.append(15,i), 0);
  eq(e.append(15,48), 0); eq(e.push(0), 0); eq(e.initialize(), 0); eq(e.drive(), -8);
  eq(e.pc(),48); eq(e.peek(0), 1128n);
}
console.log("All five engines passed native WebAssembly checks");
JS
node "$dir/test.cjs"
echo "Binaries in $dir"
```
