module

import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms

/-! # The trailing statement of a block in check position (`Elab.Control.trailingResult`)

Upstream's `check_instruction` checks a block in check position (a function body's
trailing value, an annotated binding, a block body's trailing value) against the expected
type. Its body's trailing statement is then checked against the block's result only when it
is a construction or a leaf: a trailing nested block (`do`, `loop`, `if`, `try_table`,
legacy `try`, structured `try`, without parameters) synthesizes its own type, at its
values' natural types, and the block's end checks it (`block_keep_bool`). This holds
whether the block in check position is annotated or not. A function body, a block in
synthesis position (`let y = do T { … }`) and an `if`'s branches check their trailing
nested block against their single result.

Every case runs the production pipeline and compares it with `wax` v0.3.0
(`--validate -f wasm`). The fixtures are in `tests/wax-full/trailing-check/`, and
`check.sh` regenerates them:
* **Accepted** (`accept.wax`), byte for byte, and the certified Core validator accepts the
  module:
  * a function body's single trailing block takes the result (`fb1`–`fb4`);
  * a block in synthesis position checks its trailing nested block (`sp1`–`sp5`);
  * annotated blocks: a nested literal that is already the result type, a nested
    annotated block, and a value before a nested divergence (`an1`–`an6`);
  * an `if`'s branches check their trailing block (`ib1`–`ib3`);
  * a parameterized trailing block is a statement (`pb1`, `pb2`).
* **Rejected** (`rejects.txt`), in both binary and WAT output, at elaboration: a trailing
  nested block in a block in check position that delivers nothing (`r01`–`r03`, `r06`,
  `r07`, `r09`–`r12`, `r17`, `r18`, `r21`) or a value of its natural type other than the
  result (`r04`, `r05`, `r13`–`r16`, `r19`, `r20`, `r22`–`r24`), and controls rejected
  before this change (`r08`, and the parameterized `r25`, `r26`).

Not covered here: a `try` in check position whose own trailing statement is a nested block
(its check mode is the handlers lane's), and the value of `return`, which is not
elaborated in check position. -/

namespace Silmaril.Wasm.Wax.Full.Lower.TrailingCheckTests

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

#guard compileCore "tag c();
fn fb1() -> i32 { do { unreachable; } }
fn fb2() -> f32 { do { 1; } }
fn fb3() -> i32 { loop { unreachable; } }
fn fb4() -> f32 { try { 1; } catch [] }
fn sp1() -> i32 { let y = do i32 { do { unreachable; } }; y; }
fn sp2() -> f32 { let y = do f32 { do { 1; } }; y; }
fn sp3() -> i32 { let y = 'l: do i32 { do { br 'l 1; } }; y; }
fn sp4(k: i32) -> f32 { let y = do f32 { if k { 1; } else { 2; } }; y; }
fn sp5() -> f32 { let y = do f32 { try { 1; } catch [] }; y; }
fn an1() -> i32 { do i32 { do { 1; } } }
fn an2() -> i32 { do i32 { do i32 { unreachable; } } }
fn an3() -> f32 { do f32 { do f32 { 1; } } }
fn an4() -> f32 { loop { do f32 { 1; } } }
fn an5(k: i32) -> f32 { do f32 { if k => f32 { 1; } else { 2; } } }
fn an6() -> i32 { do i32 { do { unreachable; 1; } } }
fn ib1(k: i32) -> i32 { if k { do { unreachable; } } else { 1; } }
fn ib2(k: i32) -> i32 { if k => i32 { do { unreachable; } } else { 1; } }
fn ib3(k: i32) -> f32 { if k { do { 1; } } else { 2.5; } }
fn pb1() -> f32 { do f32 { 1.5; do (f32) -> f32 { _; } } }
fn pb2() -> f32 { do { 1.5; do (f32) -> f32 { _; } } }
" == .ok ("0061736d01000000011b066000017f6000017d60017f017d60017f017f60017d017d60000003151400010001000100020100000101020003030201010d030100050ab102140600027f000b0b0a00027d430000803f0b0b0600037f000b0b0b001f7d00430000803f0b0b0f01017f027f027f000b0b210020000b1301017d027d027d430000803f0b0b210020000b1201017f027f027f41010c010b0b210020000b1b01017d027d2000047d430000803f0543000000400b0b210120010b1401017d027d1f7d00430000803f0b0b210020000b0a00027f027f41010b0b0b0900027f027f000b0b0b0d00027d027d430000803f0b0b0b0d00037d027d430000803f0b0b0b1500027d2000047d430000803f0543000000400b0b0b0b00027f027f0041010b0b0b0e002000047f027f000b0541010b0b0e002000047f027f000b0541010b0b15002000047d027d430000803f0b0543000020400b0b0d00027d430000c03f02040b0b0b0d00027d430000c03f02040b0b0b00ad01046e616d650165140003666231010366623202036662330303666234040373703105037370320603737033070373703408037370350903616e310a03616e320b03616e330c03616e340d03616e350e03616e360f036962311003696232110369623312037062311303706232023109040100017905010001790601000179070200016b01017908010001790d0100016b0f0100016b100100016b110100016b030601060100016c0b0401000163", true)

/-- The rejected bodies. -/
def rejects : List String := [
  "fn r01() -> i32 { do { do { unreachable; } } }",
  "fn r02() -> i32 { do i32 { do { unreachable; } } }",
  "fn r03() -> i32 { 'l: do i32 { do { br 'l 1; } } }",
  "fn r04() -> f32 { do f32 { do { 1; } } }",
  "fn r05() -> f32 { do { do { 1; } } }",
  "fn r06() -> i32 { let x: i32 = do { do { unreachable; } }; x; }",
  "fn r07() -> i32 { do i32 { do { return 1; } } }",
  "fn r08() -> i32 { do i32 { loop { } } }",
  "fn r09() -> i32 { do i32 { loop { unreachable; } } }",
  "fn r10(k: i32) -> i32 { do i32 { if k { unreachable; } else { unreachable; } } }",
  "fn r11() -> f32 { 'l: do f32 { do { br 'l 1; } } }",
  "fn r12() -> i32 { do { do { do { unreachable; } } } }",
  "fn r13() -> f32 { do f32 { do { unreachable; 1; } } }",
  "fn r14() -> f32 { let y: f32 = do f32 { do { 1; } }; y; }",
  "fn r15(k: i32) -> f32 { do f32 { if k { 1; } else { 2; } } }",
  "fn r16() -> f32 { loop { do { 1; } } }",
  "fn r17(k: i32) -> i32 { if k { do { do { unreachable; } } } else { 1; } }",
  "fn r18() -> f32 { 'l: do { do { br 'l 1; } } }",
  "fn r19() -> f32 { do { 'l: do { br 'l 1; } } }",
  "fn r20() -> f32 { do f32 { try { 1; } catch [] } }",
  "fn r21() -> i32 { do i32 { try { throw c(); } catch [] } }",
  "fn r22() -> f32 { do f32 { try_legacy { 1; } catch { _ => { 2.5; } } } }",
  "fn r23() -> f32 { loop f32 { do { 1; } } }",
  "fn r24() -> f32 { do f32 { 'l: do { br 'l 1.5; } } }",
  "fn r25() -> f32 { do f32 { 1; do (i32) -> i32 { _; } } }",
  "fn r26() -> f32 { 1; do (i32) -> i32 { _; } }"
]

/-- Rejected at elaboration (a typing error), in binary and in WAT output. -/
def rejectedBoth (body : String) : Bool :=
  let src := ("tag c();\n" ++ body ++ "\n").toUTF8
  let typing {α : Type} : Except Error α → Bool
    | .error (.typing _) => true
    | _ => false
  typing (compile {} src) && typing (compileWat {} .wax src)

#guard rejects.all rejectedBoth

end

end Silmaril.Wasm.Wax.Full.Lower.TrailingCheckTests
