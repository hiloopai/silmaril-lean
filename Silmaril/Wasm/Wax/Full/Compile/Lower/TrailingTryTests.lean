module

import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms

/-! # A `try` in check position (`Elab.Handlers.checked`, `Elab.Handlers.settleTrailing`)

Upstream's `check_instruction` types a `try_table`, legacy `try` or structured `try` in
check position, annotated or not, through `block_keep_bool`: its body's trailing nested
block (`do`, `loop`, `if`, a `try`, without parameters) synthesizes its own type, at its
values' natural types, and a catch handler or arm, typed against the inferring cell,
does too. A `try` in synthesis position checks its trailing nested block against its
result. The handlers lane's check mode (`checked`) elaborates the `try` as the lane does
(`tryTableDeclared`, `tryLegacyDeclared`, `tryCatchDeclared`) with `settle`, which gives
only the trailing block's result cells their natural types (`settleTrailing`).

A block-construct operand of `suspend`, the resume family, `switch` and `k::bind` is not in
check position: upstream fills its omitted result and synthesizes it
(`annotate_omitted_block`), so its trailing nested block is checked against that result
(`annotateOmitted`, `elabOperands`).

Every case runs the production pipeline and compares it with `wax` v0.3.0
(`--validate -f wasm`). The fixtures are in `tests/wax-full/trailing-try/`, and `check.sh`
regenerates them:
* **Accepted**, byte for byte:
  * `accept.wax` (the certified Core validator accepts it): `try_table` and structured
    `try` with a trailing leaf, an explicitly typed nested block, a declared result, a
    branch to the `try`'s label (its value is checked against the result), a handler's
    leaf, payload hole or branch, a synthesis-position `try`, an annotated `try` without
    results, a parameterized `try` (declined by check mode) (`tt1`–`tt8`, `tc1`–`tc7`);
    controls of the trailing-block rule (`tn1`, `tn2`) and of the function end's retag
    (`fr1`, `fr2`);
  * `accept-legacy.wax`: the legacy `try` cases (`tl1`–`tl8`);
  * `operands.wax` and `operands-legacy.wax`: block-construct operands of `suspend` and
    `resume` whose trailing statement is a nested block (`op1`–`op6`, `ol1`).
* **Rejected** (`rejects.txt`), in both binary and WAT output, at elaboration: in all three
  encodings, a `try` in check position (unannotated, annotated, or under an annotated
  binding) whose body's trailing nested block, or a handler's or arm's, delivers a value
  of another natural type (`r01`–`r16`); controls rejected before this change (`r17`–`r22`:
  the trailing-block rule, the retag's arity, annotated `try` with several or no results
  in a single-value position, a nested divergence). -/

namespace Silmaril.Wasm.Wax.Full.Lower.TrailingTryTests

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
tag p(f32);
fn tt1() -> f32 { try { 1; } catch [] }
fn tt2() -> f32 { try { do { 1.5 as f32; } } catch [] }
fn tt3() -> f32 { try f32 { 1; } catch [] }
fn tt4() -> f32 { let y = try f32 { do { 1; } } catch []; y; }
fn tt5() -> f32 { 'l: try { do { br 'l 1; } 2.5 as f32; } catch [] }
fn tt6(k: i32) -> f32 { 'l: try { if k { br 'l 1; } do { 2.5 as f32; } } catch [] }
fn tt7() -> i32 { try () -> () { unreachable; } catch [] }
fn tt8() -> f32 { 1.5 as f32; try (f32) -> f32 { _; } catch [] }
fn tc1() -> f32 { try { 1; } catch { _ => { 2.5 as f32; } } }
fn tc2() -> f32 { try { do { 1.5 as f32; } } catch { _ => { 2.5 as f32; } } }
fn tc3() -> f32 { try { throw c(); } catch { _ => { 1; } } }
fn tc4() -> f32 { try { throw c(); } catch { _ => { do { 1.5 as f32; } } } }
fn tc5() -> f32 { let y = try f32 { do { 1; } } catch { _ => { 2.5 as f32; } }; y; }
fn tc6() -> f32 { 'l: try { throw c(); } catch { _ => { br 'l 1; } } }
fn tc7() -> f32 { try { throw p(1.5 as f32); } catch { p => { _; } } }
fn tn1() -> f32 { do f32 { do { 1.5 as f32; } } }
fn tn2() -> f32 { let y = do f32 { do { 1; } }; y; }
fn fr1() -> i32 { do { unreachable; } }
fn fr2() -> (i32, i32) { do () -> (i32, i32) { unreachable; } }
" == .ok ("0061736d01000000011f076000017d60017f017d6000017f6000027f7f60017d017d60000060017d00031413000000000001020000000000000000000002030d0502000500060af502130b001f7d00430000803f0b0b0e001f7d00027d430000c03f0b0b0b0b001f7d00430000803f0b0b1401017d1f7d00027d430000803f0b0b210020000b15001f7d000240430000803f0c010b43000020400b0b1a001f7d0020000440430000803f0c010b027d43000020400b0b0b07001f7f00000b0b0b00430000c03f1f04000b0b1a00027d02401f7d010200430000803f0b0c010b43000020400b0b1d00027d02401f7d010200027d430000c03f0b0b0c010b43000020400b0b1700027d02401f7d01020008000b0c010b430000803f0b0b1a00027d02401f7d01020008000b0c010b027d430000c03f0b0b0b2301017d027d02401f7d010200027d430000803f0b0b0c010b43000020400b210020000b1900027d02401f7d01020008000b0c010b430000803f0c000b0b1800027d027d1f7d01000100430000c03f08010b0c010b0b0b0d00027d027d430000c03f0b0b0b1301017d027d027d430000803f0b0b210020000b0600027f000b0b06000203000b0b00fa01046e616d6501601300037474310103747432020374743303037474340403747435050374743606037474370703747438080374633109037463320a037463330b037463340c037463350d037463360e037463370f03746e311003746e32110366723112036672320215040301000179050100016b0c010001791001000179037109040100016c050100016c080200046a6f696e01056361746368090200046a6f696e010563617463680a0200046a6f696e010563617463680b0200046a6f696e010563617463680c0200046a6f696e010563617463680d0200016c010563617463680e0200046a6f696e010563617463680b0702000163010170", true)

-- Legacy exceptions and stack switching: upstream's bytes.
#guard (compileCore "tag c();
tag p(f32);
fn tl1() -> f32 { try_legacy { 1; } catch { _ => { 2.5 as f32; } } }
fn tl2() -> f32 { try_legacy { do { 1.5 as f32; } } catch { _ => { 2.5 as f32; } } }
fn tl3() -> f32 { try_legacy { throw c(); } catch { _ => { 1; } } }
fn tl4() -> f32 { try_legacy { throw c(); } catch { _ => { do { 1.5 as f32; } } } }
fn tl5() -> f32 { let y = try_legacy f32 { do { 1; } } catch { _ => { 2.5 as f32; } }; y; }
fn tl6() -> f32 { 'l: try_legacy { throw c(); } catch { _ => { br 'l 1; } } }
fn tl7() -> f32 { try_legacy { throw p(1.5 as f32); } catch { p => { _; } _ => { 2.5 as f32; } } }
fn tl8() -> i32 { try_legacy { throw c(); } catch { _ => { return 2; } } }
").map (·.1) == .ok "0061736d010000000110046000017d6000017f60000060017d0003090800000000000000010d0502000200030a9001081000067d430000803f1943000020400b0b1300067d027d430000c03f0b1943000020400b0b0d00067d080019430000803f0b0b1000067d080019027d430000c03f0b0b0b1901017d067d027d430000803f0b1943000020400b210020000b0f00067d080019430000803f0c000b0b1400067d430000c03f080107011943000020400b0b0b00067f08001941020f0b0b0049046e616d650129080003746c310103746c320203746c330303746c340403746c350503746c360603746c370703746c380206010401000179030601050100016c0b0702000163010170"
#guard (compileCore "type ft0 = fn() -> i32;
type k0 = cont ft0;
type ff = fn(f32) -> f32;
type kf = cont ff;
tag yf(f32) -> f32;
tag c();
fn op1() -> f32 { suspend yf(try { 1; } catch []); }
fn op2() -> f32 { suspend yf(try { do { 1; } } catch []); }
fn op3() -> f32 { suspend yf(do { do { 1; } }); }
fn op4(k: &kf) -> f32 { k.resume(try { throw c(); } catch { _ => { do { 1; } } }); }
fn op5(k: &kf) -> f32 { k.resume(loop { do { 1; } }); }
fn op6(k: &kf) -> f32 { k.resume(if 1 { do { 1; } } else { 2; }); }
").map (·.1) == .ok "0061736d01000000011b076000017f5d0060017d017d5d026000017d60016403017d6000000307060404040505050d0502000200060a7e060d001f7d00430000803f0be2000b10001f7d00027d430000803f0b0be2000b0f00027d027d430000803f0b0be2000b1f00027d02401f7d01020008010b0c010b027d430000803f0b0b2000e303000b1200037d027d430000803f0b0b2000e303000b1a004101047d027d430000803f0b0543000000400b2000e303000b0068046e616d65011f0600036f703101036f703202036f703303036f703404036f703505036f7036021003030100016b040100016b050100016b031001030200046a6f696e01056361746368041204000366743001026b300202666603026b660b080200027966010163"
#guard (compileCore "type ff = fn(f32) -> f32;
type kf = cont ff;
fn ol1(k: &kf) -> f32 { k.resume(try_legacy { do { 1; } } catch { _ => { 2.5 as f32; } }); }
").map (·.1) == .ok "0061736d01000000010e0360017d017d5d0060016401017d030201020a1a011800067d027d430000803f0b1943000020400b2000e301000b0020046e616d6501060100036f6c31020601000100016b0409020002666601026b66"

/-- The rejected bodies. -/
def rejects : List String := [
  "fn r01(k: i32) -> f32 { try { do { 1; } } catch [] }",
  "fn r02(k: i32) -> f32 { try { if k { 1; } else { 2; } } catch [] }",
  "fn r03() -> f32 { try f32 { do { 1; } } catch [] }",
  "fn r04() -> f32 { let y: f32 = try { do { 1; } } catch []; y; }",
  "fn r05(k: i32) -> f32 { 'l: try { 'j: do { if k { br 'j 1; } 2; } } catch [] }",
  "fn r06() -> f32 { try { do { 1; } } catch { _ => { 2.5 as f32; } } }",
  "fn r07(k: i32) -> f32 { try { if k { 1; } else { 2; } } catch { _ => { 2.5 as f32; } } }",
  "fn r08() -> f32 { try f32 { do { 1; } } catch { _ => { 2.5 as f32; } } }",
  "fn r09() -> f32 { let y: f32 = try { do { 1; } } catch { _ => { 2.5 as f32; } }; y; }",
  "fn r10() -> f32 { try { throw c(); } catch { _ => { do { 1; } } } }",
  "fn r11() -> f32 { try_legacy { do { 1; } } catch { _ => { 2.5 as f32; } } }",
  "fn r12(k: i32) -> f32 { try_legacy { if k { 1; } else { 2; } } catch { _ => { 2.5 as f32; } } }",
  "fn r13() -> f32 { try_legacy f32 { do { 1; } } catch { _ => { 2.5 as f32; } } }",
  "fn r14() -> f32 { let y: f32 = try_legacy { do { 1; } } catch { _ => { 2.5 as f32; } }; y; }",
  "fn r15() -> f32 { try_legacy { throw c(); } catch { _ => { do { 1; } } } }",
  "fn r16(k: i32) -> f32 { 'l: try_legacy { if k { br 'l 1; } do { 1; } } catch { _ => { 2.5 as f32; } } }",
  "fn r17() -> f32 { do f32 { try { 1; } catch [] } }",
  "fn r18() -> f32 { do f32 { do { 1; } } }",
  "fn r19() -> (i32, i32) { do { unreachable; } }",
  "fn r20() -> i32 { try () -> (i32, i32) { 1; 2; } catch [] }",
  "fn r21() -> i32 { let x: i32 = try_legacy () -> () { } catch { _ => { } }; x; }",
  "fn r22(k: i32) -> f32 { try { do { unreachable; } } catch [] }"
]

/-- Rejected at elaboration (a typing error), in binary and in WAT output. -/
def rejectedBoth (body : String) : Bool :=
  let src := ("tag c();\ntag p(f32);\n" ++ body ++ "\n").toUTF8
  let typing {α : Type} : Except Error α → Bool
    | .error (.typing _) => true
    | _ => false
  typing (compile {} src) && typing (compileWat {} .wax src)

#guard rejects.all rejectedBoth

end

end Silmaril.Wasm.Wax.Full.Lower.TrailingTryTests
