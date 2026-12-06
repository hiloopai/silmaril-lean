module

import Silmaril.Wasm.Wax.Full.Parse.Defs
import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Parse.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.Module.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs

/-! # Values after a divergence through a nested construct (`Elab.seqWith`, `Elab.stackAfter`)

A block, `if`, `loop` or `try` whose body does not complete is not a stack-polymorphic
instruction. As in WebAssembly, the enclosing frame's stack continues after it with the
construct's results: the values that follow are stacked and typed, holes take them, and
the frame's end is checked exactly. Only `unreachable`, `br`, `br_table`, `return`,
`throw`, `throw_ref` and `become` in the frame itself make it polymorphic, as does an
inline statement that runs one in the frame: `dispatch` and `match` (the block sequences
they stand for end with an arm in the frame) and a statement-level `#[if]`
(`Elab.inlineStatement`). At each statement, `State.reachable` is the frame's
reachability for typing (not runtime reachability), so a block after a stack-polymorphic
instruction leaves the frame polymorphic. The function end still takes its results from a
last unannotated block that does not fall through, with nothing on the stack
(`Elab.retagLastBlock`, `Elab.retagEnd`).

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
  * local initialization and reads after a nested divergence (`i1`–`i3`), and branches to
    an enclosing label after one (`x1`–`x5`);
  * holes after a block that follows a stack-polymorphic instruction: the frame stays
    polymorphic, whatever the block's own end (`p1`, `p2`);
  * the function end's retag after a nested divergence (`r1`, `r2`), and a `dispatch` arm
    that diverges only inside a nested block, which leaves the frame reachable (`d8`).
* **Accepted, legacy exceptions** (`accept-legacy.wax`, outside the Core validator's
  profile): a value after a nested divergence in a legacy `try` (`n23`), and before and
  after one whose handlers return (`l1`, `l2`).
* **Rejected** (`rejects.txt`), as upstream rejects them, at elaboration:
  * too few or too many values at an exact end (`n3`, `n4`, `n13`, `n22`, `c7`), an empty
    `loop` (`n8`);
  * holes with nothing to take after a nested divergence (`n21`);
  * a `dispatch`, `match` or `try … catch` whose arm in the frame diverges only inside a
    nested block (`d6`, `m4`, `c6`), so a hole after it has nothing to take (`d9`, `m5`),
    and values left under a `dispatch` that completes (`d7`);
  * an inferred block whose fall-through after a nested divergence delivers no value
    while a branch to its label delivers one (`x6`, `x7`), and a last block that falls
    through with nothing (`r3`).
* **Statement-level `#[if]`** (the conditional pipeline, `-f wat` without `-D`, against
  upstream's `wax -f wat --unfold` text): branches that diverge only inside a nested block leave the frame
  reachable, so a hole after them takes a value from before the guard (`c4`), and nothing
  else (`c5`, rejected as upstream does); a branch's initialization joins only with
  branches that fall through (`c6`). With one branch stack-polymorphic, the frame is
  polymorphic in that configuration only (`c10` accepted, `c9` rejected). -/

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
fn i1() -> i32 { let x: i32; do { unreachable; } x = 1; x; }
fn i2() -> i32 { let x: i32 = 0; do { unreachable; } x = 2; x; }
fn i3() -> i32 { do { unreachable; } let y = 3; y; }
fn x1() -> i32 { 'l: do i32 { do { unreachable; } br 'l 1; } }
fn x2() -> i32 { 'l: do { do { unreachable; } br 'l; } 1; }
fn x3() -> f64 { let a = 'l: do { do { unreachable; } br 'l 2.5; }; a; }
fn x4(k: i32) -> f64 { let a = 'l: do { if k { br 'l 2.5; } do { unreachable; } 3.5; }; a; }
fn x5() -> i32 { 'l: do i32 { do { br 'l 1; } 2; } }
fn p1() -> i32 { unreachable; do { }; _ + 1; }
fn p2() -> i32 { unreachable; 'l: do { br 'l; }; _ + 1; }
fn r1(k: i32) -> i32 { if k { do { unreachable; } } else { do { unreachable; } } }
fn r2() -> i32 { do { unreachable; }; do { unreachable; }; }
fn d8(x: i32) -> i32 { 4; dispatch x [else 'b] { 'b: { do { return 1; } } } _ + 1; }
" == .ok ("0061736d0100000001390c5f027f007c006000017d6000017f60017f017d6000027f7d600001640060017f017f60016d017f60016d017d6000017c60017f017c600000032b2a01010202030104040102010305050101060606030307070802020101020202020202090a0202020602060d0301000b0ac3062a0b000240000b430000c03f0b0b00430000c03f0240000b0b0b0041010240000b41026a0b0b000240000b410541016a0b190020000440430000803f0f0543000000400f0b43000060400b1400027d0240430000c03f0c010b43000020400b0b0d000240000b410143000020400b0d0041010240000b43000020400b0e00027d0240000b430000c03f0b0b0600027f000b0b0f00027d0240000b00430000c03f0b0b1200027d200004400005000b43000020400b0b140041014400000000000000400240000bfb00000b14000240000b4101440000000000000040fb00000b0f001f7d000240000b430000c03f0b0b1000430000a0400240430000803f0f0b0b0d00024020000e00000b41010f0b14000240024020000e0101000b41010f0b41020f0b16000240024020000e0101000b41010f0b41020f41050b1c0041050240024020000e0101000b430000803f0f0b43000000400f0b210041050240024020000e0101000b430000803f0f0b43000000400f43000000400b1500024002402000d5001a0c010b417f0f0b41000f0b1700024002402000d5001a0c010b417f0f0b41000f41030b1d004105024002402000d5001a0c010b430000803f0f0b43000000000f0b1e00027f024002401f7f02000000020108000b0c020b41010f0b41020f0b0b20000240024002401f4002000000020108000b0c020b41010f0b41020f0b41030b1d00430000a040024002401f4001020008000b0c010b430000803f0f0b0b2700430000a0400240024002401f4002000000020108000b0c020b430000803f0f0b0240000b0b0b0f0002401f4001020008000b0b41040b0e01017f0240000b4101210020000b1201017f410021000240000b4102210020000b0e01017f0240000b4103210020000b0d00027f0240000b41010c000b0b0d0002400240000b0c000b41010b1a01017c027c0240000b4400000000000004400c000b210020000b2801017c027c200004404400000000000004400c010b0240000b440000000000000c400b210120010b0e00027f024041010c010b41020b0b09000002400b41016a0b0b000002400c000b41016a0b10002000047f027f000b05027f000b0b0b0a000240000b027f000b0b15004104024020000e00000b024041010f0b41016a0b008a04046e616d6501b3012a00026e3101026e3202026e3503026e3604026e3705026e3906036e313007036e313108036e313209036e31350a036e31370b036e31380c036e31390d036e32300e036e32340f036e3235100264311102643212026433130264341402643515026d3116026d3217026d3318026331190263321a0263331b0263341c0263351d0269311e0269321f02693320027831210278322202783323027834240278352502703126027032270272312802723229026438025911040100016b0b0100016b100100017811010001781201000178130100017814010001781501000176160100017617010001761d010001781e010001781f010001792201000161230200016b010161270100016b290100017803da0115050100016f100100016211020001610101621202000161010162130200016101016214020001610101621502000764656661756c74010361726d1602000764656661756c74010361726d1702000764656661756c74010361726d180300046a6f696e010763617463685f3102056361746368190300046a6f696e010763617463685f31020563617463681a0200046a6f696e010563617463681b0300046a6f696e010763617463685f31020563617463681c01000168200100016c210100016c220100016c230100016c240100016c260100016c29010001620404010001530a090100020001780101790b0401000163", true)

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
  ("fn c7() -> f32 { 5; try { throw c(); } catch { _ => { return 1.0 as f32; } } 2.0 as f32; }", none),
  ("fn x6(k: i32) -> f64 { let a = 'l: do { if k { br 'l 2.5; } do { unreachable; } }; a; }", none),
  ("fn x7() -> i32 { let a = 'l: do { do { br 'l 1; } }; a; }", none),
  ("fn d9(x: i32) -> i32 { dispatch x [else 'b] { 'b: { do { return 1; } } } _ + 1; }", some "Expecting 1 value(s) from the stack, but there are 0."),
  ("fn m5(v: &?eq) -> i32 { match v { _ => { do { return 0; } } } _ + 1; }", some "Expecting 1 value(s) from the stack, but there are 0."),
  ("fn r3() -> i32 { do { unreachable; }; do { }; }", none)
]

#guard rejects.all fun (body, msg) =>
  match compile ("tag c();\ntype S = { x: i32, y: f64 };\n" ++ body) with
  | .error m => match msg with
    | some x => (m.splitOn x).length > 1
    | none => true
  | .ok _ => false

/-! ## Statement-level `#[if]` -/

/-- A statement-level `#[if]` through the conditional pipeline, as Wax WAT. -/
def condWat (src : String) : Except Pipeline.Error String :=
  Pipeline.compileWat {} .wax src.toUTF8

/-- The tokens of a WAT text: the pipeline and upstream (`wax -f wat --unfold`) print the
same unfolded instructions, laid out differently. -/
def tokens (s : String) : List String :=
  (s.splitOn " ").flatMap (·.splitOn "\n") |>.filter (· ≠ "")

/-- The pipeline's output for `src` has the tokens of upstream's (`wax -f wat --unfold`). -/
def sameTokens (src upstream : String) : Bool :=
  match condWat src with
  | .ok w => tokens w == tokens upstream
  | .error _ => false

#guard sameTokens "fn c4() -> i32 { 1; #[if(a)] { do { return 1; } } #[else] { do { return 2; } } _ + 2; }\n"
  "(func $c4 (result i32)\n  i32.const 1\n  (@if $a\n    (@then\n      block\n        i32.const 1\n        return\n      end)\n    (@else\n      block\n        i32.const 2\n        return\n      end))\n  i32.const 2\n  i32.add\n)\n"
#guard sameTokens "fn c6() -> i32 { let x: i32; #[if(a)] { x = 1; } #[else] { do { return 2; } } x; }\n"
  "(func $c6 (result i32)\n  (local $x i32)\n  (@if $a\n    (@then i32.const 1 local.set $x)\n    (@else\n      block\n        i32.const 2\n        return\n      end))\n  local.get $x\n)\n"
#guard sameTokens "fn c10() -> i32 { 1; #[if(a)] { return 1; } #[else] { do { return 2; } } _ + 2; }\n"
  "(func $c10 (result i32)\n  i32.const 1\n  (@if $a\n    (@then i32.const 1 return)\n    (@else\n      block\n        i32.const 2\n        return\n      end))\n  i32.const 2\n  i32.add\n)\n"
-- Rejected at elaboration, with upstream's message.
#guard [ "fn c5() -> i32 { #[if(a)] { do { return 1; } } #[else] { do { return 2; } } _ + 2; }\n",
    "fn c9() -> i32 { #[if(a)] { return 1; } #[else] { do { return 2; } } _ + 2; }\n" ].all fun src =>
  match condWat src with
  | .error (.typing m) => (m.splitOn "Expecting 1 value(s) from the stack, but there are 0.").length > 1
  | _ => false

end

end Silmaril.Wasm.Wax.Full.Lower.NestedDivergenceTests
