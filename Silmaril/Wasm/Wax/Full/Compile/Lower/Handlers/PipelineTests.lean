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

/-! # The handlers check mode through the production pipeline

These tests compile Wax source with the production entry points, and nothing local:
* `parseString`;
* `Lower.lowerModule`, which elaborates with the registered `Elab.configWith`, so it
  includes `Handlers.checked`;
* `Resolve.module_` and `Binary.outputBytes`.

Each module's bytes are compared with `wax` v0.3.0 (`wax M.wax --validate -f wasm`), byte
for byte, `name` section included. The payload of each module in the Core profile is
also checked by the certified validator (`Bridge.validateCore?`, sound for Core 3.0
`ModuleValid`). The fixtures are `tests/wax-full/handlers/pipeline.wax` and
`legacy.wax`, and `tests/wax-full/handlers/check.sh` regenerates the bytes.

**What check position decides.** Upstream's `block_contents` elaborates a function's
trailing statement against the function's single result (`check_instruction`). An
unannotated `try` there takes that result (`annotate_omitted_block`):
* `b2` is a structured `try` whose arms leave values, the B2 case of `Handlers.Tests`;
* `tt` and `tc` are `try`s whose every branch diverges (`return`). Without the check
  mode they would get an empty block type, and the function would end without its `i32`.

**Outside check position** the same `try` infers its result (`trycatch_inference`), as
the last section checks.
-/

namespace Silmaril.Wasm.Wax.Full.Lower.HandlersPipelineTests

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

def pipelineWax : String := "tag myexn(i32);
tag e0();
fn b2(k: i32) -> i32 { try { k; } catch { e0 => { 0; } } }
fn tt(k: i32) -> i32 { try { return 1; } catch [] }
fn tc(k: i32) -> i32 { try { return 1; } catch { _ => { return 2; } } }
"

-- `b2`, `tt` and `tc`: upstream's bytes, and a valid Core module. The bodies are
-- `block $join (result i32)` ladders and `try_table (result i32)`, as in upstream's WAT.
#guard compile pipelineWax == .ok ("0061736d01000000010d0360017f017f60017f006000000304030000000d0502000100020a38031500027f02401f7f0100010020000b0c010b41000b0b09001f7f0041010f0b0b1600027f02401f7f01020041010f0b0c010b41020f0b0b0055046e616d65010d03000262320102747402027463021003000100016b010100016b020100016b031f02000200046a6f696e01056361746368020200046a6f696e010563617463680b0c0200056d7965786e01026530", true)

-- A legacy `try` whose branches diverge, in the same position: `try (result i32)`.
-- Legacy exceptions are outside the certified Core validator's profile, so only the
-- bytes are compared.
#guard (compile "tag e0();
fn tl(k: i32) -> i32 { try_legacy { return 1; } catch { _ => { return 2; } } }
").map (·.1) == .ok "0061736d0100000001090260017f017f600000030201000d030100010a0e010c00067f41010f1941020f0b0b001b046e616d650105010002746c020601000100016b0b050100026530"

/-! ## Outside check position: `trycatch_inference`

An unannotated structured `try` whose type is not given by its context infers its result.
It joins every value reaching its end: the body's completion, the last arm's completion,
and the branches to its label. Fixture `infer.wax`:
* `i1`: an unannotated `let` initializer;
* `i2`: the arm diverges;
* `i3`: the body diverges;
* `i4`: `br 't _` from an arm to the `try`'s label;
* `i5`: an arm whose payload is its result;
* `i7`: under `as i64_s`;
* `i8`: no value, as a statement;
* `i9`: under `+`.

The `try_table` and the `join` block take the inferred type. -/

#guard compile "tag myexn(i32);
tag e0();
fn i1(k: i32) -> i32 { let x = try { k; } catch { e0 => { 0; } }; x; }
fn i2(k: i32) -> i32 { let x = try { k; } catch { _ => { return 0; } }; x; }
fn i3(k: i32) -> i32 { let x = try { throw e0(); } catch { e0 => { 5; } }; x; }
fn i4(k: i32) -> i32 { let x = 't: try { k; } catch { myexn => { br 't _; } }; x; }
fn i5(k: i32) -> i32 { let x = try { k; } catch { myexn => { } }; x; }
fn i7(k: i32) -> i64 { let x = try { k; } catch { e0 => { 7; } } as i64_s; x; }
fn i8(k: i32) { try { nop; } catch { e0 => { } }; }
fn i9(k: i32) -> i32 { (try { 1; } catch { e0 => { 2; } }) + k; }
" == .ok ("0061736d0100000001120460017f017f60017f017e60017f0060000003090800000000000102000d0502000200030ad401081b01017f027f02401f7f0100010020000b0c010b41000b210120010b1b01017f027f02401f7f01020020000b0c010b41000f0b210120010b1b01017f027f02401f7f0100010008010b0c010b41050b210120010b1b01017f027f027f1f7f0100000020000b0c010b0c000b210120010b1901017f027f027f1f7f0100000020000b0c010b0b210120010b1c01017e027f02401f7f0100010020000b0c010b41070bac210120010b1200024002401f4001000100010b0c010b0b0b1800027f02401f7f0100010041010b0c010b41020b20006a0b00eb01046e616d650121080002693101026932020269330302693404026935050269370602693807026939023b08000200016b010178010200016b010178020200016b010178030200016b010178040200016b010178050200016b010178060100016b070100016b037608000200046a6f696e01056361746368010200046a6f696e01056361746368020200046a6f696e01056361746368030200017401056361746368040200046a6f696e01056361746368050200046a6f696e01056361746368060200046a6f696e01056361746368070200046a6f696e010563617463680b0c0200056d7965786e01026530", true)

-- Exits whose types have no common supertype are rejected, as upstream rejects them
-- (`infer-reject.wax`).
#guard match compile "tag myexn(i32);
tag e0();
fn i6(k: i32) -> i32 { let x = try { k; } catch { e0 => { 1.5; } }; 0; }
" with
  | .error _ => true
  | .ok _ => false

/-! ## Continuation ascriptions (`cont_cast_target`)

`e as &k` with a target in the continuation hierarchy is a compile-time ascription:
accepted exactly when the operand's type is already a subtype of the target, and lowered
to the operand alone. The handlers lane owns it; the gc lane declines it. Fixtures
`ascribe-upcast.wax` (the corpus case `stack-switching/upcast_resume.wax`), `ascribe.wax`
and `ascribe-downcast.wax` (`stack-switching/reject_cont_downcast.wax`). Stack switching is
outside the certified Core validator's profile, so only the bytes are compared. -/

-- An upcast selects the supertype's `resume` immediate (`resume $k0`) without a cast.
#guard (compile "// An upcast ascription selects the supertype's resume immediate without emitting a cast.
type ft0 = open fn(i32) -> i32;
type k0 = open cont ft0;
type ft1 : ft0 = fn(i32) -> i32;
type k1 : k0 = cont ft1;

#[export = \"upcast\"]
fn upcast(c: &k1, x: i32) -> i32 { (c as &k0).resume(x); }
").map (·.1) == .ok "0061736d01000000012005500060017f017f50005d004f010060017f017f4f01015d02600264037f017f03020104070a010675706361737400000a0b01090020012000e301000b0030046e616d6501090100067570636173740209010002000163010178041304000366743001026b30020366743103026b31"

-- Identity, widening to `&?cont`, and `null as &?k` (`ref.null $k`).
#guard (compile "type ft = fn() -> i32;
type k = cont ft;
fn same(c: &k) -> i32 { (c as &k).resume(); }
fn widen(c: &k) -> &?cont { c as &?cont; }
fn nul() -> &?k { null as &?k; }
").map (·.1) == .ok "0061736d010000000118056000017f5d0060016401017f60016401016860000163010304030203040a130307002000e301000b040020000b0400d0010b0031046e616d65011303000473616d650105776964656e02036e756c020b02000100016301010001630408020002667401016b"

-- A downcast is rejected with upstream's message: there is no runtime continuation cast.
#guard match compile "// A downcast to a continuation type is rejected: there is no runtime continuation cast.
type ft = fn() -> i32;
type k = cont ft;
#[export = \"f\"]
fn f(c: &?cont) -> i32 { (c as &k).resume(); }
" with
  | .error m => (m.splitOn "A cast to a continuation type is a compile-time ascription").length > 1
  | .ok _ => false

/-! ## Catch arms that use the payload through `_` (stack holes, #7917)

A catch arm is entered with the caught values on the stack, and `_` takes them:
* `myexn => { _ = _; br 't 0; }` drops the payload, and `_ & => { throw_ref _; }` rethrows;
* `myexn => { br 't _; }` branches with the payload;
* `myexn & => { let r: &exn = _; _ = _; r; }` binds the `&exn` above the payload;
* in a legacy handler, `myexn => { _; }` returns the payload.

Fixtures `holes.wax` and `holes-legacy.wax`; the bytes are upstream's. -/

-- The structured forms: upstream's bytes, and a valid Core module.
#guard compile "tag myexn(i32);
tag e0();
fn h_rethrow(k: i32) -> i32 { 't: try i32 { k; } catch { myexn => { _ = _; br 't 0; } _ & => { throw_ref _; } } }
fn h_br(k: i32) -> i32 { 't: try i32 { k; } catch { myexn => { br 't _; } } }
fn h_ref(k: i32) -> &exn { 't: try &exn { throw e0(); } catch { myexn & => { let r: &exn = _; _ = _; r; } } }
" == .ok ("0061736d0100000001190560017f017f60017f0164696000027f646960017f006000000304030000010d0502000300040a55031f00027f026469027f1f7f02000000030120000b0c020b1a41000c010b0a0b0b1500027f027f1f7f0100000020000b0c010b0c000b0b1d0101646902646902021f64690101000008010b0c010b21011a20010b0b0073046e616d650119030009685f72657468726f770104685f62720205685f726566021303000100016b010100016b020200016b010172032e030003000174010763617463685f31020563617463680102000174010563617463680202000174010563617463680b0c0200056d7965786e01026530", true)

-- The legacy handler: upstream's bytes (legacy exceptions are outside the Core profile).
#guard (compile "tag myexn(i32);
tag e0();
fn h_legacy(k: i32) -> i32 { try_legacy i32 { k; } catch { myexn => { _; } _ => { 0; } } }
").map (·.1) == .ok "0061736d01000000010d0360017f017f60017f00600000030201000d0502000100020a0e010c00067f200007001941000b0b0028046e616d65010b010008685f6c6567616379020601000100016b0b0c0200056d7965786e01026530"

/-! ## Block parameters on `try_table` and legacy `try`

A `try` with parameters takes its arguments off the stack, as a parameterized `do` does.
Its body starts with them, and its holes can take them. Fixture `params.wax` (bytes and
the certified validator):
* `t1`: `x; try (i32) -> i32 { _ + 1; } catch []`;
* `t4`: a parameter rethrown as a payload, caught into an outer block;
* `t5`: two parameters;
* `t6`: `br 't _`, the parameter as the try's result;
* `t7`: no results, the parameter dropped;
* `r6`: a catch to the function's label (depth 0);
* `r10`: an empty body, whose parameter is its result;
* `s8`: as a statement before a hole.

Fixture `params-legacy.wax` (bytes):
* `t3` and `s7`: legacy `try` with a handler;
* `r12`: a handler whose `_` takes the tag's payload. A handler does not see the
  block's parameters. -/

#guard compile "tag myexn(i32);
tag e0();
fn t1(x: i32) -> i32 { x; try (i32) -> i32 { _ + 1; } catch []; }
fn t4(x: i32) -> i32 { 'h: do i32 { x; try (i32) -> () { throw myexn(_); } catch [myexn -> 'h]; 0; } }
fn t5(x: i32, y: i32) -> i32 { x; y; try (i32, i32) -> i32 { _ + _; } catch []; }
fn t6(x: i32) -> i32 { x; 't: try (i32) -> i32 { br 't _; } catch []; }
fn t7(x: i32) { x; try (i32) { _ = _; } catch []; }
fn r6(x: i32) -> i32 'f: { x; try (i32) -> i32 { _ + 1; } catch [myexn -> 'f]; }
fn r10(x: i32) -> i32 { x; try (i32) -> i32 { } catch []; }
fn s8(x: i32) -> i32 { x; try (i32) -> i32 { _ + 1; } catch []; _; }
" == .ok ("0061736d0100000001130460017f017f60027f7f017f60017f0060000003090800000100020000000d0502000200030a65080b0020001f000041016a0b0b1200027f20001f020100000008000b41000b0b0b00200020011f01006a0b0b0a0020001f00000c000b0b090020001f02001a0b0b0e0020001f000100000041016a0b0b080020001f00000b0b0b0020001f000041016a0b0b0072046e616d65012208000274310102743402027435030274360402743705027236060372313007027338022c0800010001780101000178020200017801017903010001780401000178050100017806010001780701000178030b02010100016803010001740b0c0200056d7965786e01026530", true)

#guard (compile "tag myexn(i32);
tag e0();
fn t3(x: i32) -> i32 { x; try_legacy (i32) -> i32 { _ + 1; } catch { e0 => { 0; } }; }
fn s7(x: i32) -> i32 { x; try_legacy (i32) -> i32 { _ + 1; } catch { e0 => { 0; } }; _; }
fn r12(x: i32) -> i32 { x; try_legacy (i32) -> i32 { _ + 1; } catch { myexn => { _ ; } }; }
").map (·.1) == .ok "0061736d01000000010d0360017f017f60017f006000000304030000000d0502000100020a2c030e002000060041016a070141000b0b0e002000060041016a070141000b0b0c002000060041016a07000b0b0035046e616d65010e03000274330102733702037231320210030001000178010100017802010001780b0c0200056d7965786e01026530"

/-- The bodies of `params-rejects.txt`, each rejected by upstream, with upstream's message
where the lane reports the same one:
* `t2`, `s1`: parameters on the structured `try`, which upstream never accepts;
* `r1`, `r3`, `r11`: with parameters, omitted or declared results are not inferred, so a
  leftover value remains;
* `r4`: a parameterized `try` as an operand;
* `r7`: an argument of the wrong type;
* `r8`: no argument on the stack;
* `r9`: an extra value;
* `r13`: a hole in a handler whose tag has no payload. -/
def paramRejects : List (String × Option String) := [
  ("fn t2(x: i32) -> i32 { x; try (i32) -> i32 { _ + 1; } catch { e0 => { 0; } }; }", some "cannot take parameters"),
  ("fn s1(x: i32) { x; try (i32) -> () { _ = _; } catch { e0 => { } }; }", some "cannot take parameters"),
  ("fn r1(x: i32) -> i32 { x; try (i32) { _ + 1; } catch []; }", some "This value remains on the stack."),
  ("fn r3(x: i32) -> i32 { x; try_legacy (i32) { _ + 1; } catch { e0 => { 0; } }; _; }", some "This value remains on the stack."),
  ("fn r4(x: i32) -> i32 { x; let y = try (i32) -> i32 { _ + 1; } catch []; y; }", none),
  ("fn r7(x: i64) -> i32 { x; try (i32) -> i32 { _ + 1; } catch []; }", none),
  ("fn r8() -> i32 { try (i32) -> i32 { _ + 1; } catch []; }", some "Expecting 1 argument(s) from the stack, but there are 0."),
  ("fn r9(x: i32) -> i32 { x; x; try (i32) -> i32 { _ + 1; } catch []; }", none),
  ("fn r11(x: i32) -> i32 { x; try (i32) -> i32 { 1; } catch []; }", some "This value remains on the stack."),
  ("fn r13(x: i32) -> i32 { x; try_legacy (i32) -> i32 { _ + 1; } catch { e0 => { _; } }; }", some "Expecting 1 value(s) from the stack, but there are 0.")
]

#guard paramRejects.all fun (body, msg) =>
  match compile ("tag myexn(i32);\ntag e0();\n" ++ body) with
  | .error m => match msg with
    | some x => (m.splitOn x).length > 1
    | none => true
  | .ok _ => false

/-! ## A dead literal in a legacy `try` (`try-table-option.t/legacy.wax`)

Upstream's `test/cram-tests/try-table-option.t/legacy.wax`, verbatim (`legacy-dead.wax`).
In `inferred`, the legacy `try` gets the function's `f32` result in check position, and the
dead literal after `throw c()` takes that type (`f32.const 0`), as the file's comment says.
The values after a stack-polymorphic instruction are checked against the suffix of the
block's results (`Elab.seqWith`, `Elab.checkEnd`; see `Lower.UnreachableTests`). Before
that, the literal lowered at the default `i32`, and the pipeline rejected its own output
as invalid. The bytes are upstream's (`wax legacy.wax -o …`, no `-X`). Legacy exceptions
are outside the Core validator's profile. -/

#guard (compile "tag a(i32);
tag b(i32, i64);
tag c();

// An unannotated try whose result type comes from its context; the dead
// literal after the throw takes that type too.
fn inferred(x: f32) -> f32 {
    try_legacy {
        throw c();
        0;
    } catch {
        c => { x; }
        _ => { 1; }
    }
}

// The fresh label avoids the function's own labels; a diverging arm needs no
// exit; several values leave through one branch.
fn labels(k: i32) -> (i32, i64) {
    'join: loop {
        try_legacy {
            if k { br 'join; }
        } catch {
            a => { _ = _; return (1, 2 as i64); }
            c => { }
            _ => { }
        }
    }
    try_legacy () -> (i32, i64) {
        (k, 3 as i64);
    } catch {
        b => { _; }
        _ => { (0, 4 as i64); }
    }
}

// In expression position, with a pass-through arm.
fn expr(k: i32) -> i32 {
    k + try_legacy i32 { k; } catch { a => { _; } _ => { 0; } }
}
").map (·.1) == .ok "0061736d0100000001220760017d017d60017f027f7e60017f017f6000027f7e60017f0060027f7e006000000304030001020d07030004000500060a51031600067d080243000000000702200019430000803f0b0b280003400640200004400c020b07001a410142020f0702190b0b060320004203070119410042040b0b0f002000067f200007001941000b6a0b0049046e616d650119030008696e66657272656401066c6162656c730204657870720210030001000178010100016b020100016b030901010100046a6f696e0b0a03000161010162020163"

-- The production registry has the handlers check mode.
#guard Elab.config.checked.length == 3

end

end Silmaril.Wasm.Wax.Full.Lower.HandlersPipelineTests
