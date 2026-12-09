module

import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms

/-! # The trailing nested block of a block whose results are inferred (`Elab.Control.settleTrailingNested`)

Upstream synthesizes a block body's trailing statement against an inferring result
(`block_contents`, `Empty when is_inferring`): a trailing nested block (`do`, `loop`, `if`,
a `try`, without parameters) infers its own type at its values' natural types, and then
joins the other exits. A trailing literal is not a nested block and joins as it is. So
`if k { 2.5 as f32; } else { do { 1; } }` is rejected (`f32` against `i32`) while
`if k { 2.5 as f32; } else { 1; }` is accepted. The control lane's inferred `do`, `loop`
and `if`, and the handlers lane's inferred `try` forms (body, handlers and arms), settle the
trailing nested block's own result cells (`Elab.Control.settleTrailingNested`,
`Elab.Handlers.settleTrailing`) before the exits are joined, as they already do in check
position.

Every case runs the production pipeline and compares it with `wax` v0.3.0
(`--validate -f wasm`). The fixtures are in `tests/wax-full/infer-trailing/`, and `check.sh`
regenerates them:
* **Accepted**, byte for byte: `accept.wax` (the certified Core validator accepts it) and
  `accept-legacy.wax` (legacy `try`):
  * a trailing literal joins a typed sibling (`d1`–`d3`, `l1`);
  * a trailing nested block whose natural type is the join (`n1`, `n3`, `n5`, `n6`, `n9`,
    `n10`, `l3`), or explicitly typed (`n4`, `n7`, `n12`, `l2`);
  * values branched to an enclosing label from inside the trailing block are that label's,
    not the trailing block's (`n2`, `n8`);
  * check positions and the function end, unchanged (`n11`, `ck1`–`ck4`);
  * a structured `try`'s non-final arm completes into the next arm's entry, whose known
    types upstream checks its trailing statement against (`type_trycatch_arms`), so a
    nested block there is not settled, whether the `try` infers (`na1`–`na4`), is annotated
    (`na5`) or is in check position (`nk1`–`nk4`);
  * parameterized blocks, which are not inferring blocks here (`pb1`–`pb3`).
* **Rejected** (`rejects.txt`), in both binary and WAT output, at elaboration: an inferred
  `if`, labelled `do` or `try` (all three encodings' handlers and bodies) whose trailing
  nested block has another natural type than its sibling (`r01`–`r10`); controls rejected
  before this change (`r11`–`r17`; `r16`: a structured `try`'s last arm).

Not covered here (upstream's other rules on the same shapes, with their own scope): an
unannotated block used as a statement that leaves values, which upstream rejects as values
left on the stack (`do () -> (i32, f32) { 1; do { 2; } }`, `unreachable; do { 1.5 as f32; }`);
a nested block as an operand (`x + do { 1; }`, a branch value, a `?:` branch, a cast);
and the value of `return`. -/

namespace Silmaril.Wasm.Wax.Full.Lower.InferTrailingTests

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
fn d1(k: i32) -> f32 { let y = if k { 2.5 as f32; } else { 1; }; y; }
fn d2(k: i32) -> f32 { let y = 'l: do { if k { br 'l 2.5 as f32; } 1; }; y; }
fn d3() -> f32 { let y = try { 1; } catch { _ => { 2.5 as f32; } }; y; }
fn n1() -> i32 { let y = do { do { 1; } }; y; }
fn n2(k: i32) -> f32 { let y = 'l: do { if k { br 'l 1; } do { 2.5 as f32; } }; y; }
fn n3(k: i32) -> i32 { let y = if k { do { 1; } } else { 2; }; y; }
fn n4(k: i32) -> f32 { let y = if k { do { 1.5 as f32; } } else { 2.5 as f32; }; y; }
fn n5() -> i32 { let y = loop { do { 1; } }; y; }
fn n6() -> i32 { let y = try { do { 1; } } catch []; y; }
fn n7(k: i32) -> f32 { let y = if k { 2.5 as f32; } else { do f32 { 1; } }; y; }
fn n8(k: i32) -> f32 { let y = 'o: do { if k { br 'o 2.5 as f32; } do { if k { br 'o 1; } 3.5 as f32; } }; y; }
fn n9(k: i32) -> f64 { let y = if k { 2.5; } else { do { 1.5; } }; y; }
fn n10(k: i32) -> i64 { let y = if k { 5000000000; } else { do { 5000000001; } }; y; }
fn n11(k: i32) -> f32 { (if k { 2.5 as f32; } else { do { 1; } }); }
fn n12() -> f32 { let y = try { throw c(); } catch { _ => { do { 2.5 as f32; } } }; y; }
fn ck1() -> i64 { let x: i64 = do { 1; }; x; }
fn ck2() -> f32 { do f32 { do { 1.5 as f32; } } }
fn ck3() -> i32 { do { unreachable; } }
fn ck4() -> (i32, i32) { do () -> (i32, i32) { unreachable; } }
fn na1() -> f32 { let y = try { throw c(); } catch { c => { do { 1; } } p => { } }; y; }
fn na2() -> f32 { let y = try { throw c(); } catch { c => { do { 1.5 as f32; } } p => { } }; y; }
fn na3() -> f32 { let y = try { throw c(); } catch { c => { 1; } p => { } }; y; }
fn na4() -> f32 { let y = try { throw c(); } catch { c => { do { 1.5; } } p => { } }; y; }
fn na5() -> f32 { let y = try f32 { throw c(); } catch { c => { do { 1; } } p => { } }; y; }
fn nk1() -> f32 { try { throw c(); } catch { c => { do { 1; } } p => { } } }
fn nk2() -> f32 { try { throw c(); } catch { c => { do { 1.5 as f32; } } p => { } } }
fn nk3() -> f32 { try f32 { throw c(); } catch { c => { do { 1; } } p => { } } }
fn nk4() -> f32 { try { throw c(); } catch { c => { do { 1.5; } } p => { } } }
fn pb1() -> f32 { 1.5 as f32; do (f32) -> f32 { _; } }
fn pb2() -> f32 { 1.5 as f32; do (f32) -> f32 { _; do { unreachable; } } }
fn pb3(k: i32) -> f32 { 1.5 as f32; if k => (f32) -> f32 { let z = _; do { 1; } } else { _; } }
" == .ok ("0061736d0100000001320b60017f017d6000017d6000017f60017f017f60017f017c60017f017e6000017e6000027f7f60017d017d60000060017d0003201f000001020003000202000004050001060102070101010101010101010101000d05020009000a0ac9061f1801017d2000047d430000204005430000803f0b210120010b1c01017d027d2000044043000020400c010b430000803f0b210120010b2001017d027d02401f7d010200430000803f0b0c010b43000020400b210020000b1001017f027f027f41010b0b210020000b1f01017d027d20000440430000803f0c010b027d43000020400b0b210120010b1501017f2000047f027f41010b0541020b210120010b1b01017d2000047d027d430000c03f0b0543000020400b210120010b1001017f037f027f41010b0b210020000b1101017f1f7f00027f41010b0b210020000b1b01017d2000047d430000204005027d430000803f0b0b210120010b2b01017d027d2000044043000020400c010b027d20000440430000803f0c020b43000060400b0b210120010b2301017c2000047c44000000000000044005027c44000000000000f83f0b0b210120010b1d01017e2000047e4280e497d01205027e4281e497d0120b0b210120010b15002000047d430000204005027d430000803f0b0b0b2001017d027d02401f7d01020008000b0c010b027d43000020400b0b210020000b0d01017e027e42010b210020000b0d00027d027d430000c03f0b0b0b0600027f000b0b06000207000b0b2701017d027d027d02401f7d0200000000010108000b0c020b027d430000803f0b0b0b210020000b2701017d027d027d02401f7d0200000000010108000b0c020b027d430000c03f0b0b0b210020000b2401017d027d027d02401f7d0200000000010108000b0c020b430000803f0b0b210020000b2701017d027d027d02401f7d0200000000010108000b0c020b027d430000c03f0b0b0b210020000b2701017d027d027d02401f7d0200000000010108000b0c020b027d430000803f0b0b0b210020000b2100027d027d02401f7d0200000000010108000b0c020b027d430000803f0b0b0b0b2100027d027d02401f7d0200000000010108000b0c020b027d430000c03f0b0b0b0b2100027d027d02401f7d0200000000010108000b0c020b027d430000803f0b0b0b0b2100027d027d02401f7d0200000000010108000b0c020b027d430000c03f0b0b0b0b0a00430000c03f02080b0b0e00430000c03f02080240000b0b0b1801017d430000c03f200004082101027d430000803f0b0b0b00ba04046e616d650190011f00026431010264320202643303026e3104026e3205026e3306026e3407026e3508026e3609026e370a026e380b026e390c036e31300d036e31310e036e31320f03636b311003636b321103636b331203636b3413036e613114036e613215036e613316036e613417036e613518036e6b3119036e6b321a036e6b331b036e6b341c037062311d037062321e03706233028d0116000200016b010179010200016b01017902010001790301000179040200016b010179050200016b010179060200016b01017907010001790801000179090200016b0101790a0200016b0101790b0200016b0101790c0200016b0101790d0100016b0e010001790f01000178130100017914010001791501000179160100017917010001791e0200016b01017a0386020e010100016c020200046a6f696e01056361746368040100016c0a0100016f0e0200046a6f696e01056361746368130300046a6f696e010763617463685f3102056361746368140300046a6f696e010763617463685f3102056361746368150300046a6f696e010763617463685f3102056361746368160300046a6f696e010763617463685f3102056361746368170300046a6f696e010763617463685f3102056361746368180300046a6f696e010763617463685f3102056361746368190300046a6f696e010763617463685f31020563617463681a0300046a6f696e010763617463685f31020563617463681b0300046a6f696e010763617463685f31020563617463680b0702000163010170", true)

-- Legacy exceptions: upstream's bytes.
#guard (compileCore "tag c();
fn l1() -> f32 { let y = try_legacy { 1; } catch { _ => { 2.5 as f32; } }; y; }
fn l2() -> f32 { let y = try_legacy { throw c(); } catch { _ => { do { 2.5 as f32; } } }; y; }
fn l3() -> i32 { let y = try_legacy { do { 1; } } catch { _ => { 2; } }; y; }
").map (·.1) == .ok "0061736d01000000010c036000017d6000017f6000000304030000010d030100020a43031601017d067d430000803f1943000020400b210020000b1601017d067d080019027d43000020400b0b210020000b1301017f067f027f41010b1941020b210020000b002c046e616d65010d0300026c3101026c3202026c330210030001000179010100017902010001790b0401000163"

/-- The rejected bodies. -/
def rejects : List String := [
  "fn r01(k: i32) -> f32 { let y = if k { 2.5 as f32; } else { do { 1; } }; y; }",
  "fn r02(k: i32) -> f32 { let y = 'l: do { if k { br 'l 2.5 as f32; } do { 1; } }; y; }",
  "fn r03() -> f32 { let y = try { do { 1; } } catch { _ => { 2.5 as f32; } }; y; }",
  "fn r04() -> f32 { let y = try_legacy { do { 1; } } catch { _ => { 2.5 as f32; } }; y; }",
  "fn r05(k: i32) -> f32 { let y = if k { do { 2.5 as f32; } } else { do { 1; } }; y; }",
  "fn r06(k: i32) -> f64 { let y = if k { 2.5; } else { do { 1; } }; y; }",
  "fn r07(k: i32) -> i64 { let y = if k { 5000000000; } else { do { 1; } }; y; }",
  "fn r08(k: i32) -> f32 { let y = if k { 2.5 as f32; } else { do { do { 1; } } }; y; }",
  "fn r09(k: i32) -> f32 { let y = if k { 2.5 as f32; } else { if k { 1; } else { 2; } }; y; }",
  "fn r10(k: i32) -> f32 { let y = if k { 2.5 as f32; } else { 'j: do { br 'j 1; } }; y; }",
  "fn r11() -> f32 { let y = try { throw c(); } catch { c => { 2.5 as f32; } _ => { do { 1; } } }; y; }",
  "fn r12() -> f32 { let y = do { do { 1; } }; y; }",
  "fn r13() -> f32 { let y = loop { do { 1; } }; y; }",
  "fn r14() -> f32 { let y = try { throw c(); } catch { _ => { do { 1; } } }; y; }",
  "fn r15(k: i32) -> f32 { let y = if k { 2.5 as f32; } else { do { unreachable; } }; y; }",
  "fn r16() -> f32 { let y = try { throw c(); } catch { c => { 2.5 as f32; } p => { do { 1; } } }; y; }",
  "fn r17() -> f32 { 1.5 as f32; do (f32) { do { 1; } } }"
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

end Silmaril.Wasm.Wax.Full.Lower.InferTrailingTests
