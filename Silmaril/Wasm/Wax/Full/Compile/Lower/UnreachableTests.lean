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
  * a hole after a reset (`s4`).
* **Rejected** (`rejects.txt`), as upstream rejects them:
  * a dead value of a wrong concrete type (`p2`, `p17`, `p20`, `p22`);
  * a dead float where an `i32` is required (`p16`, `p23`);
  * more dead values than results (`p4`). -/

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
" == .ok ("0061736d010000000121076000017d6000027f7d60017f017d6000017f60017d027f7d6000027d7d600000031a19000101000002000300000004000000000000030000020005000d030100060ad202190b00027d0043000000000b0b0b0002010043000000000b0b0d00020100410143000000400b0b0e00027d00410000430000803f0b0b0600027d000b0b13002000047d00430000000005430000803f0b0b08000043000000000b1501017c027c0044000000000000e03f0b210041010b0d00027d41010043000000000b0b0b00027d0043f902954f0b0b0700027d08000b0b080002010020000b0b0900027d0041001a0b0b0d00027d0043000000000c000b0b0b00037d0043000000000b0b0f00027d0043000000000240000b0b0b0a00027d00410008000b0b0e00027d004100430000c03f0f0b0b08004101001a41020b0e00027d430000c03f0240000b0b0b1000027d00430000000002400c000b0b0b1100027d00430000000020000440000b0b0b0c00027d004300000000010b0b1300020500410000430000803f43000000400b0b0c01017f027d00410021000b0b00a601046e616d650170190002703101027033020270350302703604027037050370313106037031320703703133080370313409037031350a037031380b037031390c037032310d037032340e037032350f02733110027332110273331202733413027335140273361502733716027338170273391803733130021a05050100016307010001780b010001781501000163180100017a030b020d0100016c140101016c0b0401000163", true)

/-- The rejected bodies, with upstream's message where the lane reports the same one. -/
def rejects : List (String × Option String) := [
  ("fn p2(x: i64) -> f32 { do f32 { unreachable; x; } }", none),
  ("fn p4() -> f32 { do f32 { unreachable; 0; 1; } }", some "This value remains on the stack."),
  ("fn p16() -> i32 { do i32 { unreachable; 1.5; } }", none),
  ("fn p17(x: i32) -> f32 { do f32 { unreachable; x; } }", none),
  ("fn p20(x: i32) -> (i32, f32) { do () -> (i32, f32) { unreachable; x; } }", none),
  ("fn p22() -> f32 { do f32 { unreachable; let y = 0; y; } }", none),
  ("fn p23() -> i32 { do i32 { unreachable; return 0; 1.5; } }", none)
]

#guard rejects.all fun (body, msg) =>
  match compile ("tag c();\n" ++ body) with
  | .error m => match msg with
    | some x => (m.splitOn x).length > 1
    | none => true
  | .ok _ => false

end

end Silmaril.Wasm.Wax.Full.Lower.UnreachableTests
