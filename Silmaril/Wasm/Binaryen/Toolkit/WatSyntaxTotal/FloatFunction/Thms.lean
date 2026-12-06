module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatFunction.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportModule.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatFunction.Readback

/-! # Exported float-constant functions: module text read-back

`FloatConstFunctionsExports` modules round-trip through **real WAT text**: canonical syntax,
`renderWatDocument?`, the production lexer `sexpWatFullExec? .core3` and the production parser
`parseSupported?` give back the module itself, with every float body's exact bits (signed zero,
infinities, NaN sign and payload, subnormals). This composes the instruction-level float inverse
(`f32Const_roundTrip`, `f64Const_roundTrip`) through an abstract leaf-body `FuncInverse` lemma into
the existing `TypeImportsMemoriesGlobalsFuncsExports` read-back.

**Scope.** Text read-back for this subprofile only. It is not Wasm validation and not WAT module
completeness in general.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-- Every float-constant function condition is discharged. -/
theorem floatConstFunctionsExports_member {m : Wasm.Module} (h : FloatConstFunctionsExports m) :
    TypeImportsMemoriesGlobalsFuncsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatFunction.floatConstFunctionsExports_member h

/-- **Executable round trip with every stage named.** -/
theorem floatConstFunctionsExports_text_roundtrip {m : Wasm.Module}
    (h : FloatConstFunctionsExports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  typeImportsMemoriesGlobalsFuncsExports_text_roundtrip (floatConstFunctionsExports_member h)

/-- **Executable round trip.** -/
theorem floatConstFunctionsExports_canonicalReadback {m : Wasm.Module}
    (h : FloatConstFunctionsExports m) : canonicalReadback? m = some m :=
  typeImportsMemoriesGlobalsFuncsExports_canonicalReadback (floatConstFunctionsExports_member h)

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
