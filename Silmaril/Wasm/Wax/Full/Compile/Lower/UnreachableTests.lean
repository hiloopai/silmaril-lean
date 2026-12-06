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

/-! # Values after a stack-polymorphic instruction (`Elab.seqWith`, `Elab.checkEnd`)

After `unreachable`, `br`, `br_table`, `return`, `throw`, `throw_ref` or `become`, the
enclosing frame's operand stack is polymorphic. The values pushed after it are still
stacked, and at the block's end they are checked against the suffix of its results, as
WebAssembly's `pop_vals` at `end` does. So a dead literal takes the result type
(`do f32 { unreachable; 0; }` is `f32.const 0`), a dead value of another concrete type
is rejected, more dead values than results are rejected, and a second stack-polymorphic
instruction drops what was pushed before it.

Every case runs the production pipeline (`parseString` → `lowerModule` →
`Resolve.module_` → `Binary.outputBytes`) and compares it with `wax` v0.3.0
(`--validate -f wasm`), byte for byte. The certified Core validator accepts the module.
The fixtures are in `tests/wax-full/unreachable/`, and `check.sh` regenerates them:
* **Accepted** (`accept.wax`):
  * the dead suffix of one and of two results (`p1`, `p3`, `p5`, `p19`);
  * a reset by a second `unreachable`, a `throw` or a `return` (`p6`, `s2`, `s3`, `s9`);
  * a genuinely polymorphic end with nothing pushed (`p7`, `p18`);
  * `if` and `loop` (`p11`, `p25`);
  * the function's own end (`p12`);
  * an inferred block whose result comes from its dead value (`p13`, `f64`);
  * a value before the divergence (`p14`);
  * a large literal (`p15`);
  * a dead value taken by a hole (`p21`, `s10`);
  * `br` (`p24`);
  * nested blocks and an `if` after the divergence, which do not reset the stack or make
    the frame reachable again (`s1`, `s6`, `s7`);
  * a value before a nested diverging block (`s5`);
  * a hole after a reset (`s4`);
  * a function whose last statement is an unannotated block, `loop` or `if` that diverges:
    it keeps no results when a stack-polymorphic instruction came first or values are
    already on the stack (`r_a`, `r_b`, `r_c`, `r_d`, `r_f`, `r_h`, `r_i`), and a block whose
    label is taken after a `throw` stays resultless (`r_j`, `r_n`). The function end takes
    its results from such a block only when it diverged through it (`Elab.retagEnd`);
  * an inferred `if` or legacy `try` whose dead branch value joins its sibling's
    (`ifeq`, `tryeq`; the dead literal takes the sibling's type in `flex`, `tryflex`,
    the legacy ones in `accept-legacy.wax`,
    and through a labelled block's `br` in `brdead`): the values after a
    stack-polymorphic instruction are an exit of the inferred result (`Elab.endExits`).
* **Rejected** (`rejects.txt`), as upstream rejects them:
  * a dead value of a wrong concrete type (`p2`, `p17`, `p20`, `p22`);
  * a dead float where an `i32` is required (`p16`, `p23`);
  * more dead values than results (`p4`);
  * an inferred `if` or legacy `try` whose dead exit is narrower or wider than its
    reachable sibling's (`ifw`, `tryw`, `wide`, `trywide`), or of another type
    (`ifbadeq`, `trybadeq`). Upstream infers one result, so it rejects the two-value
    ones too. -/

namespace Silmaril.Wasm.Wax.Full.Lower.UnreachableTests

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
fn p1() -> f32 { do f32 { unreachable; 0; } }
fn p3() -> (i32, f32) { do () -> (i32, f32) { unreachable; 0; } }
fn p5() -> (i32, f32) { do () -> (i32, f32) { unreachable; 1; 2; } }
fn p6() -> f32 { do f32 { unreachable; 0; unreachable; 1; } }
fn p7() -> f32 { do f32 { unreachable; } }
fn p11(c: i32) -> f32 { if c => f32 { unreachable; 0; } else { 1; } }
fn p12() -> f32 { unreachable; 0; }
fn p13() -> i32 { let x = do { unreachable; 0.5; }; 1; }
fn p14() -> f32 { do f32 { 1; unreachable; 0; } }
fn p15() -> f32 { do f32 { unreachable; 5000000000; } }
fn p18() -> f32 { do f32 { throw c(); } }
fn p19(x: f32) -> (i32, f32) { do () -> (i32, f32) { unreachable; x; } }
fn p21() -> f32 { do f32 { unreachable; 0; _ = _; } }
fn p24() -> f32 { 'l: do f32 { unreachable; br 'l 0; } }
fn p25() -> f32 { loop f32 { unreachable; 0; } }
fn s1() -> f32 { do f32 { unreachable; 0; do { unreachable; }; } }
fn s2() -> f32 { do f32 { unreachable; 0; throw c(); } }
fn s3() -> f32 { do f32 { unreachable; 0; return 1.5 as f32; } }
fn s4() -> i32 { 1; unreachable; _ = _; 2; }
fn s5() -> f32 { do f32 { 1.5; do { unreachable; }; } }
fn s6() -> f32 { do f32 { unreachable; 0; 'l: do { br 'l; }; } }
fn s7(c: i32) -> f32 { do f32 { unreachable; 0; if c { unreachable; } } }
fn s8() -> f32 { do f32 { unreachable; 0; nop; } }
fn s9() -> (f32, f32) { do () -> (f32, f32) { unreachable; 0; unreachable; 1; 2; } }
fn s10() -> f32 { do f32 { unreachable; 0; let z: i32 = _; } }
fn r_a() -> f32 { unreachable; 0; do { unreachable; }; }
fn r_b() -> f32 { unreachable; 0; loop { unreachable; }; }
fn r_c(k: i32) -> f32 { unreachable; 0; if k { unreachable; } else { unreachable; }; }
fn r_d() -> (i32, f32) { unreachable; 0; do { unreachable; }; }
fn r_f() -> f32 { 1.5; do { return 2.5 as f32; }; }
fn r_h() -> f32 { unreachable; do { unreachable; }; }
fn r_i() -> (i32, f32) { unreachable; do { unreachable; }; }
fn r_j() -> f32 { throw c(); 0; 'l: do { br 'l; }; }
fn r_n() -> f32 { throw c(); 'l: do { br 'l; }; }
fn ifeq(k: i32) -> f64 { let a = if k { unreachable; 1.5; } else { 2.5; }; a; }
fn flex(k: i32, y: f32) -> f32 { let a = if k { unreachable; 1; } else { y; }; a; }
fn brdead(k: i32) -> f64 { let a = 'l: do { if k { br 'l 2.5; } unreachable; 1; }; a; }
" == .ok ("0061736d01000000012c096000017d6000027f7d60017f017d6000017f60017d027f7d6000027d7d60017f017c60027f7d017d600000032625000101000002000300000004000000000000030000020005000000020100000100000607060d030100080aa304250b00027d0043000000000b0b0b0002010043000000000b0b0d00020100410143000000400b0b0e00027d00410000430000803f0b0b0600027d000b0b13002000047d00430000000005430000803f0b0b08000043000000000b1501017c027c0044000000000000e03f0b210041010b0d00027d41010043000000000b0b0b00027d0043f902954f0b0b0700027d08000b0b080002010020000b0b0900027d0041001a0b0b0d00027d0043000000000c000b0b0b00037d0043000000000b0b0f00027d0043000000000240000b0b0b0a00027d00410008000b0b0e00027d004100430000c03f0f0b0b08004101001a41020b0e00027d430000c03f0240000b0b0b1000027d00430000000002400c000b0b0b1100027d00430000000020000440000b0b0b0c00027d004300000000010b0b1300020500410000430000803f43000000400b0b0c01017f027d00410021000b0b0c000043000000000240000b0b0c000043000000000340000b0b1000004300000000200004400005000b0b0c000043000000000240000b0b1000430000c03f024043000020400f0b0b0700000240000b0b0700000240000b0b0e000800430000000002400c000b0b0900080002400c000b0b2101017c2000047c0044000000000000f83f054400000000000004400b210120010b1601017d2000047d00430000803f0520010b210220020b2501017c027c200004404400000000000004400c010b0044000000000000f03f0b210120010b009702046e616d6501b101250002703101027033020270350302703604027037050370313106037031320703703133080370313409037031350a037031380b037031390c037032310d037032340e037032350f027331100273321102733312027334130273351402733615027337160273381702733918037331301903725f611a03725f621b03725f631c03725f641d03725f661e03725f681f03725f692003725f6a2103725f6e2204696665712304666c65782406627264656164023a09050100016307010001780b010001781501000163180100017a1b0100016b220200016b010161230300016b010179020161240200016b010161031a050d0100016c140101016c200100016c210100016c240100016c0b0401000163", true)

-- The legacy-`try` cases (`accept-legacy.wax`): upstream's bytes (legacy exceptions are
-- outside the Core validator's profile).
#guard (compile "tag c();
fn tryeq(k: i32) -> f64 { let a = try_legacy { throw c(); 1.5; } catch { _ => { 2.5; } }; a; }
fn tryflex(k: i32, y: f32) -> f32 { let a = try_legacy { throw c(); 1; } catch { _ => { y; } }; a; }
").map (·.1) == .ok "0061736d01000000010f0360017f017c60027f7d017d60000003030200010d030100020a38022001017c067c080044000000000000f83f194400000000000004400b210120010b1501017d067d0800430000803f1920010b210220020b0034046e616d65011102000574727965710107747279666c6578021402000200016b010161010300016b0101790201610b0401000163"

/-- The rejected bodies, with upstream's message where the lane reports the same one. -/
def rejects : List (String × Option String) := [
  ("fn p2(x: i64) -> f32 { do f32 { unreachable; x; } }", none),
  ("fn p4() -> f32 { do f32 { unreachable; 0; 1; } }", some "This value remains on the stack."),
  ("fn p16() -> i32 { do i32 { unreachable; 1.5; } }", none),
  ("fn p17(x: i32) -> f32 { do f32 { unreachable; x; } }", none),
  ("fn p20(x: i32) -> (i32, f32) { do () -> (i32, f32) { unreachable; x; } }", none),
  ("fn p22() -> f32 { do f32 { unreachable; let y = 0; y; } }", none),
  ("fn p23() -> i32 { do i32 { unreachable; return 0; 1.5; } }", none),
  ("fn ifw(k: i32) -> f64 { let (a, b) = if k { unreachable; 1.5; } else { (1, 2.5); }; b; }", none),
  ("fn tryw(k: i32) -> f64 { let (a, b) = try_legacy { throw c(); 1.5; } catch { _ => { (1, 2.5); } }; b; }", none),
  ("fn wide(k: i32) -> f64 { let a = if k { unreachable; 1; 2.5; } else { 3.5; }; a; }", none),
  ("fn trywide(k: i32) -> f64 { let a = try_legacy { throw c(); 1; 2.5; } catch { _ => { 3.5; } }; a; }", none),
  ("fn ifbadeq(k: i32, x: i64) -> f64 { let a = if k { unreachable; x; } else { 2.5; }; a; }", none),
  ("fn trybadeq(k: i32, x: i64) -> f64 { let a = try_legacy { throw c(); x; } catch { _ => { 2.5; } }; a; }", none)
]

#guard rejects.all fun (body, msg) =>
  match compile ("tag c();\n" ++ body) with
  | .error m => match msg with
    | some x => (m.splitOn x).length > 1
    | none => true
  | .ok _ => false

end

end Silmaril.Wasm.Wax.Full.Lower.UnreachableTests
