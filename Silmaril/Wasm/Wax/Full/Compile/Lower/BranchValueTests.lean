module

import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms

/-! # A nested block as a branch value (`Elab.Control.settleOperand`)

Upstream synthesizes the value of `br`, `br_if` and `br_table` and checks it against the
label's types afterwards, even inside a block in check position: an unannotated nested
block there infers its type at its values' natural types, so `'l: do f32 { br 'l do { 1; }; }`
is rejected while `'l: do f32 { br 'l 1; }` is accepted. The control lane settles a branch
value's nested blocks (each element of a value tuple `(v₁, …)`), and only their result
cells, before delivering the values to the label (`settleOperand`).

Every case runs the production pipeline and compares it with `wax` v0.3.0
(`--validate -f wasm`). The fixtures are in `tests/wax-full/branch-values/`, and `check.sh`
regenerates them:
* **Accepted** (`accept.wax`), byte for byte, and the certified Core validator accepts it:
  branch values that are literals, explicitly typed or annotated nested blocks, or nested
  blocks of the label's natural type, in `br`, `br_if`, `br_table` and value tuples
  (`v1`–`v9`); positions upstream checks against an expected type, the surrounding frame and
  `if` branches, unchanged (`ck1`–`ck9`, including a `?:` in check position and under
  `return`).
* **Rejected** (`rejects.txt`), in both binary and WAT output, at elaboration: a nested block
  of another natural type as the value of `br`, `br_if` or `br_table`, alone or in a tuple,
  including inside a block in check position (`r01`–`r10`); controls rejected before this
  change (`r11`–`r13`).

Not covered here (with their own scope): a nested block as an operand of a binary or unary
operator, of a cast, or as a `?:` branch, which upstream also synthesizes; an unannotated
statement block that leaves values; the value of `return`. -/

namespace Silmaril.Wasm.Wax.Full.Lower.BranchValueTests

meta section

open Pipeline

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList[n % 16]!
def hex (b : ByteArray) : String :=
  String.ofList (b.toList.flatMap fun x => [hexDigit (x.toNat / 16), hexDigit x.toNat])

/-- Source to module bytes through the production pipeline, and whether the certified
Core validator accepts the payload. -/
def compileCore (src : String) : Except String (String × Bool) := do
  let m ← (parseString src).mapError fun _ => "parse error"
  let t ← Lower.lowerModule m
  let o ← Resolve.module_ {} t
  let bytes ← Binary.outputBytes o
  return (hex bytes, (Bridge.validateCore? o.payload).isSome)

#guard compileCore "type S = {x: f32};
fn g64(v: i64) -> i64 { v; }
fn v1() -> f32 { 'l: do f32 { br 'l do { 1.5 as f32; }; } }
fn v2() -> f32 { 'l: do f32 { br 'l 1; } }
fn v3() -> f32 { 'l: do f32 { br 'l do f32 { 1; }; } }
fn v4(k: i32) -> f32 { 'l: do f32 { br_if 'l (1, k); } }
fn v5(k: i32) -> f32 { 'l: do f32 { br_if 'l (do { 1.5 as f32; }, k); } }
fn v6(k: i32) -> f32 { 'l: do f32 { br_table ['l, else 'l] (1, k); } }
fn v7(k: i32) -> (i32, f32) { 'l: do () -> (i32, f32) { br_table ['l, else 'l] (1, 2, k); } }
fn v8() -> (i32, f32) { 'l: do () -> (i32, f32) { br 'l (do { 1; }, 2.5 as f32); } }
fn v9() -> f32 { 'l: loop f32 { br 'l; } }
fn ck1() -> i64 { g64(do { 1; }); }
fn ck2() -> i64 { let x: i64 = do { 1; }; x; }
fn ck3() -> &S { {S| x: do { 1; }}; }
fn ck4() -> f32 { do { 1; } }
fn ck5(k: i32) -> f32 { if k { do { 1; } } else { 2.5 as f32; } }
fn ck6() -> f32 { 1; _ + 0.5 as f32; }
fn ck7(x: f32) -> f32 { let y = x; y + 1; }
fn ck8(k: i32) -> f32 { let y: f32 = k ? do { 1; } : 2.5 as f32; y; }
fn ck9(k: i32) -> f32 { return k ? do { 1; } : 2.5 as f32; }
" == .ok ("0061736d01000000012c095f017d0060017e017e6000017d60017f017d60017f027f7d6000027f7d6000017e600001640060017d017d031413010202020303030405020606070203020803030aa50213040020000b0f00027d027d430000c03f0b0c000b0b0c00027d430000803f0c000b0b0f00027d027d430000803f0b0c000b0b0e00027d430000803f20000d000b0b1100027d027d430000c03f0b20000d000b0b1000027d430000803f20000e0100000b0b120002054101430000004020000e0100000b0b11000205027f41010b43000020400c000b0b0700037d0c000b0b0900027e42010b10000b0d01017e027e42010b210020000b0d00027d430000803f0bfb00000b0a00027d430000803f0b0b15002000047d027d430000803f0b0543000020400b0b0d00430000803f430000003f920b1001017d200021012001430000803f920b1801017d027d430000803f0b430000204020001b210120010b1300027d430000803f0b430000204020001b0f0b00d701046e616d6501571300036736340102763102027632030276330402763405027635060276360702763708027638090276390a03636b310b03636b320c03636b330d03636b340e03636b350f03636b361003636b371103636b381203636b3902390a0001000176040100016b050100016b060100016b070100016b0b010001780e0100016b1002000178010179110200016b010179120100016b032e09010100016c020100016c030100016c040100016c050100016c060100016c070100016c080100016c090100016c0404010001530a06010001000178", true)

/-- The rejected bodies. -/
def rejects : List String := [
  "fn r01() -> f32 { 'l: do f32 { br 'l do { 1; }; } }",
  "fn r02() -> i64 { 'l: do i64 { br 'l do { 1; }; } }",
  "fn r03(k: i32) -> f32 { 'l: do f32 { br 'l if k { 1; } else { 2; }; } }",
  "fn r04() -> f32 { 'l: do f32 { br 'l (do { 1; }); } }",
  "fn r05(k: i32) -> f32 { 'l: do f32 { br_if 'l (do { 1; }, k); } }",
  "fn r06(k: i32) -> (i32, f32) { 'l: do () -> (i32, f32) { br_if 'l (1, do { 2; }, k); } }",
  "fn r07(k: i32) -> f32 { 'l: do f32 { br_table ['l, else 'l] (do { 1; }, k); } }",
  "fn r08(k: i32) -> (i32, f32) { 'l: do () -> (i32, f32) { br_table ['l, else 'l] (1, do { 2; }, k); } }",
  "fn r09() -> (i32, f32) { 'l: do () -> (i32, f32) { br 'l (1, do { 2; }); } }",
  "fn r10() -> f32 { let y: f32 = 'l: do { br 'l do { 1; }; }; y; }",
  "fn r11() -> f32 { let y = 'l: do { br 'l do { 1; }; }; y; }",
  "fn r12() -> f32 { 'l: do f32 { br 'l do { do { 1; } }; } }",
  "fn r13(k: i32) -> f32 { let y: f32 = k ? do { do { 1; } } : 2.5 as f32; y; }"
]

/-- Rejected at elaboration (a typing error), in binary and in WAT output. -/
def rejectedBoth (body : String) : Bool :=
  let src := (body ++ "\n").toUTF8
  let typing {α : Type} : Except Error α → Bool
    | .error (.typing _) => true
    | _ => false
  typing (compile {} src) && typing (compileWat {} .wax src)

#guard rejects.all rejectedBoth

end

end Silmaril.Wasm.Wax.Full.Lower.BranchValueTests
