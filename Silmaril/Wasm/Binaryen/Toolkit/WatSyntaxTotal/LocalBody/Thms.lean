module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LocalBody.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.StraightBody.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LocalBody.Readback

/-! # Straight-line bodies with parameters, locals and local access: read-back

* **indexed instructions**: `local.get`, `local.set` and `local.tee` are #8605 `PrefixInverse`
  instructions for every anonymous index (`localStraightInstr_prefix`).
* **function inverse** (`localFunction_inverse`): any declared parameters, numeric locals
  (`(local t …)`, read back by `values_inverse`) and a straight-line body, in an anonymous
  identifier context.
* **module read-back**: `LocalFunctionsExports` is included in #8595's
  `ReadbackGlobalsFuncsExports` and inherits its executable text round trip; #8605's
  `StraightFunctionsExports` is included in it.

Local indices are not checked against the parameter and local count, and operand stacks are not
typed: text read-back, not scope or stack validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-- Numeric constants, binary operators and local access are `PrefixInverse` instructions. -/
theorem localStraightInstr_prefix {i : Instr} (h : LocalStraightInstr i) : PrefixInverse i :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.localStraightInstr_prefix h

/-- **Function inverse** with any parameters, numeric locals and a straight-line body. -/
theorem localFunction_inverse {I : Text.Core.IdCtx} {type : TypeIdx} {ls : List ValType}
    {is : List Instr} (h : ∀ i ∈ is, PrefixInverse i) (hl : ∀ t ∈ ls, NumVal t)
    (hll : ls.length < 2 ^ 32)
    (hft : ∃ ft, functionType? I type = some ft ∧
      (I ++ { locals := List.replicate ft.params.length none ++ ls.map (fun _ => none) }).Ok) :
    FuncInverse I ⟨type, ls, is⟩ :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.localFunction_inverse h hl hll hft

theorem localFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : LocalFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.localFunction_funcInverse h

theorem localFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : LocalFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.localFunction_funcOK h

/-- Every global and function condition is discharged. -/
theorem localFunctionsExports_member {m : Wasm.Module} (h : LocalFunctionsExports m) :
    ReadbackGlobalsFuncsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.localFunctionsExports_member h

/-- #8605's profile is included. -/
theorem localFunctionsExports_of_straight {m : Wasm.Module} (h : StraightFunctionsExports m) :
    LocalFunctionsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.localFunctionsExports_of_straight h

/-- **Executable round trip with every stage named.** -/
theorem localFunctionsExports_text_roundtrip {m : Wasm.Module} (h : LocalFunctionsExports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  readbackGlobalsFuncsExports_text_roundtrip (localFunctionsExports_member h)

/-- **Executable round trip.** -/
theorem localFunctionsExports_canonicalReadback {m : Wasm.Module} (h : LocalFunctionsExports m) :
    canonicalReadback? m = some m :=
  readbackGlobalsFuncsExports_canonicalReadback (localFunctionsExports_member h)

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
