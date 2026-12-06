module

import Silmaril.Wasm.Wax.Full.Parse.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
meta import Silmaril.Wasm.Wax.Full.Parse.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms

/-! # Values after a divergence through a nested construct (`Elab.seqWith`, `Elab.stackAfter`)

A block, `if`, `loop` or `try` whose body does not complete is not a stack-polymorphic
instruction. As in WebAssembly, the enclosing frame's stack continues after it with the
construct's results: the values that follow are stacked and typed, holes take them, and
the frame's end is checked exactly. Only `unreachable`, `br`, `br_table`, `return`,
`throw`, `throw_ref` and `become` in the frame itself make it polymorphic, as does an
inline statement that runs one in the frame: `dispatch` and `match` (the block sequences
they stand for end with an arm in the frame) and a statement-level `#[if]`
(`Elab.inlineStatement`). The function end still takes its results from a last
unannotated block that diverged, with nothing on the stack (`Elab.retagEnd`).

Every case runs the production pipeline (`parseString` → `lowerModule` →
`Resolve.module_` → `Binary.outputBytes`) and compares it with `wax` v0.3.0
(`--validate -f wasm`), byte for byte. The certified Core validator accepts the module
without legacy exceptions. The fixtures are in `tests/wax-full/nested-divergence/`, and
`check.sh` regenerates them:
* **Accepted** (`accept.wax`):
  * values after a nested divergence, typed against the results (`n1`, `n7`, `n9`, `n12`,
    `n18`), one and two of them (`n10`, `n11`), and taken by holes (`n5`, `n6`, `n19`,
    `n20`);
  * a value before a nested divergence that is the result (`n2`, `n25`), and a literal
    typed by it (`n25`: `5` is `f32.const 5`);
  * a nested divergence followed by `unreachable` (`n17`), in a `try` body (`n24`), and
    as the last statement with nothing on the stack (`n15`);
  * `dispatch` and `match` whose arm in the frame returns: the frame becomes polymorphic,
    so values before are dropped and values after are dead (`d1`–`d5`, `m1`–`m3`);
  * `try … catch`, a block of its own: a value before it is the result (`c3`, `c4`), as
    after it (`c2`, `c5`), and nothing when it is last (`c1`).
* **Accepted, legacy exceptions** (`accept-legacy.wax`, outside the Core validator's
  profile): a value after a nested divergence in a legacy `try` (`n23`), and before and
  after one whose handlers return (`l1`, `l2`).
* **Rejected** (`rejects.txt`), as upstream rejects them, at elaboration:
  * too few or too many values at an exact end (`n3`, `n4`, `n13`, `n22`, `c7`), an empty
    `loop` (`n8`);
  * holes with nothing to take after a nested divergence (`n21`);
  * a `dispatch`, `match` or `try … catch` whose arm in the frame diverges only inside a
    nested block (`d6`, `m4`, `c6`), and values left under a `dispatch` that completes
    (`d7`). -/

namespace Silmaril.Wasm.Wax.Full.Lower.NestedDivergenceTests

meta section

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList[n % 16]!
def hex (b : ByteArray) : String :=
  String.ofList (b.toList.flatMap fun x => [hexDigit (x.toNat / 16), hexDigit x.toNat])

/-- Source to module bytes through the production pipeline, and whether the certified
Core validator accepts the payload. -/
def compile (src : String) : Except String (String × Bool) := do
  let m ← (parseString src).mapError fun _ => "parse error"
  let t ← lowerModule m
  let o ← Resolve.module_ {} t
  let bytes ← Binary.outputBytes o
  return (hex bytes, (Bridge.validateCore? o.payload).isSome)

#guard compile "tag c();
type S = { x: i32, y: f64 };
fn n1() -> f32 { do { unreachable; }; 1.5; }
fn n2() -> f32 { 1.5; do { unreachable; }; }
fn n5() -> i32 { 1; do { unreachable; }; _ + 2; }
fn n6() -> i32 { do { unreachable; }; 5; _ + 1; }
fn n7(k: i32) -> f32 { if k { return 1.0 as f32; } else { return 2.0 as f32; }; 3.5; }
fn n9() -> f32 { 'o: do f32 { do { br 'o 1.5; }; 2.5; } }
fn n10() -> (i32, f32) { do { unreachable; }; (1, 2.5); }
fn n11() -> (i32, f32) { 1; do { unreachable; }; 2.5; }
fn n12() -> f32 { do f32 { do { unreachable; }; 1.5; } }
fn n15() -> i32 { do { unreachable; }; }
fn n17() -> f32 { do f32 { do { unreachable; }; unreachable; 1.5; } }
fn n18(k: i32) -> f32 { do f32 { if k { unreachable; } else { unreachable; }; 2.5; } }
fn n19() -> &S { 1; 2.0; do { unreachable; }; {S| y: _, x: _}; }
fn n20() -> &S { do { unreachable; }; 1; 2.0; {S| y: _, x: _}; }
fn n24() -> f32 { try { do { unreachable; }; 1.5; } catch [] }
fn n25() -> f32 { 5; do { return 1.0 as f32; } }
fn d1(x: i32) -> i32 { dispatch x [else 'b] { 'b: { return 1; } } }
fn d2(x: i32) -> i32 { dispatch x ['a, else 'b] { 'b: { return 1; } 'a: { return 2; } } }
fn d3(x: i32) -> i32 { dispatch x ['a, else 'b] { 'b: { return 1; } 'a: { return 2; } } 5; }
fn d4(x: i32) -> f32 { 5; dispatch x ['a, else 'b] { 'b: { return 1.0 as f32; } 'a: { return 2.0 as f32; } } }
fn d5(x: i32) -> f32 { 5; dispatch x ['a, else 'b] { 'b: { return 1.0 as f32; } 'a: { return 2.0 as f32; } } 2.0 as f32; }
fn m1(v: &?eq) -> i32 { match v { null => { return -1; } _ => { return 0; } } }
fn m2(v: &?eq) -> i32 { match v { null => { return -1; } _ => { return 0; } } 3; }
fn m3(v: &?eq) -> f32 { 5; match v { null => { return 1.0 as f32; } _ => { return 0.0 as f32; } } }
fn c1() -> i32 { try { throw c(); } catch { c => { return 1; } _ => { return 2; } } }
fn c2() -> i32 { try { throw c(); } catch { c => { return 1; } _ => { return 2; } } 3; }
fn c3() -> f32 { 5; try { throw c(); } catch { _ => { return 1.0 as f32; } } }
fn c4() -> f32 { 5; try { throw c(); } catch { c => { return 1.0 as f32; } _ => { do { unreachable; } } } }
fn c5() -> i32 { 'h: do { try { throw c(); } catch [_ -> 'h]; } 4; }
" == .ok ("0061736d0100000001300a5f027f007c006000017d6000017f60017f017d6000027f7d600001640060017f017f60016d017f60016d017d600000031e1d01010202030104040102010305050101060606030307070802020101020d030100090adb041d0b000240000b430000c03f0b0b00430000c03f0240000b0b0b0041010240000b41026a0b0b000240000b410541016a0b190020000440430000803f0f0543000000400f0b43000060400b1400027d0240430000c03f0c010b43000020400b0b0d000240000b410143000020400b0d0041010240000b43000020400b0e00027d0240000b430000c03f0b0b0600027f000b0b0f00027d0240000b00430000c03f0b0b1200027d200004400005000b43000020400b0b140041014400000000000000400240000bfb00000b14000240000b4101440000000000000040fb00000b0f001f7d000240000b430000c03f0b0b1000430000a0400240430000803f0f0b0b0d00024020000e00000b41010f0b14000240024020000e0101000b41010f0b41020f0b16000240024020000e0101000b41010f0b41020f41050b1c0041050240024020000e0101000b430000803f0f0b43000000400f0b210041050240024020000e0101000b430000803f0f0b43000000400f43000000400b1500024002402000d5001a0c010b417f0f0b41000f0b1700024002402000d5001a0c010b417f0f0b41000f41030b1d004105024002402000d5001a0c010b430000803f0f0b43000000000f0b1e00027f024002401f7f02000000020108000b0c020b41010f0b41020f0b0b20000240024002401f4002000000020108000b0c020b41010f0b41020f0b41030b1d00430000a040024002401f4001020008000b0c010b430000803f0f0b0b2700430000a0400240024002401f4002000000020108000b0c020b430000803f0f0b0240000b0b0b0f0002401f4001020008000b0b41040b008c03046e616d65017f1d00026e3101026e3202026e3503026e3604026e3705026e3906036e313007036e313108036e313209036e31350a036e31370b036e31380c036e31390d036e32300e036e32340f036e3235100264311102643212026433130264341402643515026d3116026d3217026d3318026331190263321a0263331b0263341c02633502330a040100016b0b0100016b1001000178110100017812010001781301000178140100017815010001761601000176170100017603b7010e050100016f100100016211020001610101621202000161010162130200016101016214020001610101621502000764656661756c74010361726d1602000764656661756c74010361726d1702000764656661756c74010361726d180300046a6f696e010763617463685f3102056361746368190300046a6f696e010763617463685f31020563617463681a0200046a6f696e010563617463681b0300046a6f696e010763617463685f31020563617463681c010001680404010001530a090100020001780101790b0401000163", true)

-- The legacy-`try` cases (`accept-legacy.wax`): upstream's bytes.
#guard (compile "tag c();
fn n23() -> f32 { try_legacy { do { unreachable; }; 1.5; } catch { _ => { 2.5; } } }
fn l1() -> f32 { 5; try_legacy { throw c(); } catch { _ => { return 1.0 as f32; } } }
fn l2() -> i32 { try_legacy { throw c(); } catch { _ => { return 2; } } 1; }
").map (·.1) == .ok "0061736d01000000010c036000017d6000017f6000000304030000010d030100020a38031400067d0240000b430000c03f1943000020400b0b1300430000a0400640080019430000803f0f0b0b0d00064008001941020f0b41010b001b046e616d65010e0300036e323301026c3102026c320b0401000163"

/-- The rejected bodies, with upstream's message where the lane reports the same one. -/
def rejects : List (String × Option String) := [
  ("fn n3() -> (f32, f32) { 1.5; do { unreachable; }; }", none),
  ("fn n4() -> f32 { do { unreachable; }; 1.5; 2.5; }", none),
  ("fn n8() -> f32 { loop { }; }", none),
  ("fn n13() -> f32 { do f32 { 1.5; 2.5; do { unreachable; }; } }", none),
  ("fn n21() -> &S { do { unreachable; }; {S| y: _, x: _}; }", some "Expecting 2 value(s) from the stack, but there are 0."),
  ("fn n22() -> i32 { 1; do { unreachable; }; 2; }", none),
  ("fn d6(x: i32) -> i32 { dispatch x ['a, else 'b] { 'b: { return 1; } 'a: { do { unreachable; } } } }", none),
  ("fn d7(x: i32) -> i32 { 1; 2; dispatch x ['a, else 'b] { 'b: { return 1; } 'a: { 3; } } }", none),
  ("fn m4(v: &?eq) -> i32 { match v { null => { return -1; } _ => { do { unreachable; } } } }", none),
  ("fn c6() -> i32 { try { throw c(); } catch { _ => { do { unreachable; } } } }", some "Expecting 1 returned value(s) from the stack, but there are 0."),
  ("fn c7() -> f32 { 5; try { throw c(); } catch { _ => { return 1.0 as f32; } } 2.0 as f32; }", none)
]

#guard rejects.all fun (body, msg) =>
  match compile ("tag c();\ntype S = { x: i32, y: f64 };\n" ++ body) with
  | .error m => match msg with
    | some x => (m.splitOn x).length > 1
    | none => true
  | .ok _ => false

end

end Silmaril.Wasm.Wax.Full.Lower.NestedDivergenceTests
