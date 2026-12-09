module

import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Validate.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs

/-! # The function end's retag of a last block, single results only (`Elab.retagLastBlock`)

Upstream gives a function body's trailing block the expected type only when the function
has a single result (`block_contents`). With several results an unannotated last block
keeps what it delivered, so a last block that never completes delivers nothing and the end
rejects it: `fn () -> (i32, i32) { do { unreachable; } }`. `Elab.retagLastBlock` gives
the last block the function's results only for a single result. A block annotated with
several results delivers them and is not concerned.

Every case runs the production pipeline and compares it with `wax` v0.3.0
(`--validate -f wasm`). The fixtures are in `tests/wax-full/retag-arity/`, and `check.sh`
regenerates them:
* **Accepted** (`accept.wax`), byte for byte, and the certified Core validator accepts the
  module: blocks, `loop` and `if` annotated with several results (`m1`–`m4`), a last block
  after a stack-polymorphic instruction (`m5`), and single-result functions whose last
  block, `loop`, `if` or structured `try` never completes (`s1`–`s5`); a legacy `try`
  (`accept-legacy.wax`, `l1`, outside the Core validator's profile).
* **Decompiler round trip**: `roundtrip.wat` (multi-result `block`, `loop` and `if`, and a
  single-result block), assembled by wasm-tools (`roundtrip.input.wasm.hex`), is
  decompiled here by the decompiler `wax-decompile` runs (`Decompile.Convert.decompileBytes`,
  `Render.render`); the text is `roundtrip.wax` (the multi-result constructs annotated);
  it compiles through the production pipeline to upstream's bytes for it, which decode
  (`Binary.Core.Decode.decodeModule`, as `wax-decompile --same`) to the input's module.
* **Rejected** (`rejects.txt`), in both binary and WAT output, at elaboration: an
  unannotated last `do`, `loop` or `if` that never completes in a function with several
  results (`r1`–`r5`), and controls rejected before this change (`r6`–`r9`). -/

namespace Silmaril.Wasm.Wax.Full.Lower.RetagArityTests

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
fn m1() -> (i32, i32) { do () -> (i32, i32) { unreachable; } }
fn m2() -> (i32, i32) { loop () -> (i32, i32) { unreachable; } }
fn m3(k: i32) -> (i32, i32) { if k => () -> (i32, i32) { unreachable; } else { 1; 2; } }
fn m4() -> (i32, i32) { do () -> (i32, i32) { return (1, 2); } }
fn m5() -> (i32, i32) { unreachable; do { unreachable; } }
fn s1() -> i32 { do { unreachable; } }
fn s2() -> i32 { loop { unreachable; } }
fn s3(k: i32) -> i32 { if k { return 1; } else { unreachable; } }
fn s4() -> i32 { try { throw c(); } catch [] }
fn s5() -> i32 { try { throw c(); } catch { _ => { return 2; } } }
" == .ok ("0061736d010000000118056000027f7f60017f027f7f6000017f60017f017f600000030b0a000001000002020302020d030100040a6a0a06000200000b0b06000300000b0b0d00200004000005410141020b0b0a000200410141020f0b0b0700000240000b0b0600027f000b0b0600037f000b0b0c002000047f41010f05000b0b08001f7f0008000b0b1500027f02401f7f01020008000b0c010b41020f0b0b0055046e616d6501290a00026d3101026d3202026d3303026d3404026d350502733106027332070273330802733409027335020b02020100016b070100016b031001090200046a6f696e010563617463680b0401000163", true)

-- The legacy `try` (`accept-legacy.wax`): upstream's bytes.
#guard (compileCore "tag c();
fn l1() -> i32 { try_legacy { throw c(); } catch { _ => { return 2; } } }
").map (·.1) == .ok "0061736d010000000108026000017f600000030201000d030100010a0d010b00067f08001941020f0b0b0012046e616d6501050100026c310b0401000163"

-- The decompiler round trip (`roundtrip.wax`).
#guard compileCore "type t_0 = fn() -> (i32, i32);
type t_1 = fn(i32) -> (i32, i32);
type t_2 = fn() -> i32;
fn f_0: t_0() -> (i32, i32) {
    do () -> (i32, i32) {
        unreachable;
    };
}
fn f_1: t_0() -> (i32, i32) {
    loop () -> (i32, i32) {
        unreachable;
    };
}
fn f_2: t_1(x_0: i32) -> (i32, i32) {
    if x_0 => () -> (i32, i32) {
        unreachable;
    } else {
        1;
        2;
    };
}
fn f_3: t_2() -> i32 {
    do i32 {
        unreachable;
    };
}
fn f_4: t_0() -> (i32, i32) {
    do () -> (i32, i32) {
        return (1, 2);
    };
}
" == .ok ("0061736d010000000110036000027f7f60017f027f7f6000017f03060500000102000a2f0506000200000b0b06000300000b0b0d00200004000005410141020b0b0600027f000b0b0a000200410141020f0b0b003d046e616d65011a050003665f300103665f310203665f320303665f330403665f3402080102010003785f300410030003745f300103745f310203745f32", true)

/-- Bytes from their hex spelling. -/
def unhex (s : String) : ByteArray :=
  let d (c : Char) : Nat := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let rec go : List Char → List UInt8
    | a :: b :: r => (d a * 16 + d b).toUInt8 :: go r
    | _ => []
  ⟨(go s.toList).toArray⟩

/-- `roundtrip.wat`, assembled by wasm-tools. -/
def roundtripInput : ByteArray := unhex "0061736d010000000110036000027f7f60017f027f7f6000017f03060500000102000a2f0506000200000b0b06000300000b0b0d00200004000005410141020b0b0600027f000b0b0a000200410141020f0b0b0017046e616d65011005000161010162020163030164040165"

/-- The decompiler's text for `roundtripInput`, as `wax-decompile` renders it. -/
def decompiled : Option String :=
  match Decompile.Convert.decompileBytes roundtripInput with
  | .ok m => (Render.render m).toOption
  | .error _ => none

-- The decompiler writes `roundtrip.wax`.
#guard decompiled == some "type t_0 = fn() -> (i32, i32);
type t_1 = fn(i32) -> (i32, i32);
type t_2 = fn() -> i32;
fn f_0: t_0() -> (i32, i32) {
    do () -> (i32, i32) {
        unreachable;
    };
}
fn f_1: t_0() -> (i32, i32) {
    loop () -> (i32, i32) {
        unreachable;
    };
}
fn f_2: t_1(x_0: i32) -> (i32, i32) {
    if x_0 => () -> (i32, i32) {
        unreachable;
    } else {
        1;
        2;
    };
}
fn f_3: t_2() -> i32 {
    do i32 {
        unreachable;
    };
}
fn f_4: t_0() -> (i32, i32) {
    do () -> (i32, i32) {
        return (1, 2);
    };
}
"

/-- The decompiled text recompiled through the production pipeline. -/
def recompiled : Option ByteArray :=
  decompiled.bind fun t => (compile {} t.toUTF8).toOption

-- It decodes to the input's module (`wax-decompile --same`).
#guard match recompiled with
  | some b => match Binary.Core.Decode.decodeModule b, Binary.Core.Decode.decodeModule roundtripInput with
    | .ok x, .ok y => toString (repr x) == toString (repr y)
    | _, _ => false
  | none => false

/-- The rejected bodies. -/
def rejects : List String := [
  "fn r1() -> (i32, i32) { do { unreachable; } }",
  "fn r2() -> (i32, i32) { loop { return (1, 2); } }",
  "fn r3(k: i32) -> (i32, i32) { if k { return (1, 2); } else { unreachable; } }",
  "fn r4() -> (i32, i32) { do { return (1, 2); } }",
  "fn r5() -> (i32, f32) { do { unreachable; } }",
  "fn r6() -> (i32, i32) { try_legacy { throw c(); } catch { _ => { unreachable; } } }",
  "fn r7() -> (i32, i32) { try { throw c(); } catch [] }",
  "fn r8() -> (i32, i32) { 'l: do { br 'l; } }",
  "fn r9() -> (i32, i32) { do { do { unreachable; } } }"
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

end Silmaril.Wasm.Wax.Full.Lower.RetagArityTests
