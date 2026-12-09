module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ConstFunction.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionExport.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatFunction.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ConstFunction

/-! # Mixed i32/f32/f64 constant functions: module text read-back

Each function is discharged by its own public per-function lemma (`i32ConstFunction_funcOK` /
`i32ConstFunction_funcInverse` for i32 bodies, `floatConstFunction_funcOK` /
`floatConstFunction_funcInverse` for float bodies), so `ConstFunctionsExports` is included in
`TypeImportsMemoriesGlobalsFuncsExports` and inherits its read-back through the production lexer
and `parseSupported?` dispatch. No dispatch is restated. Text read-back, not Wasm validation.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding.Wat

/-- Every function condition of the mixed profile is discharged. -/
theorem constFunctionsExports_member {m : Wasm.Module} (h : ConstFunctionsExports m) :
    TypeImportsMemoriesGlobalsFuncsExports m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ConstFunction.constFunctionsExports_member h

/-- **Executable round trip with every stage named.** -/
theorem constFunctionsExports_text_roundtrip {m : Wasm.Module} (h : ConstFunctionsExports m) :
    ∃ x text, moduleSyntax? m = some x ∧ renderWatDocument? x = some text ∧
      sexpWatFullExec? .core3 text = some x ∧ Wat.parseSupported? x = some m :=
  typeImportsMemoriesGlobalsFuncsExports_text_roundtrip (constFunctionsExports_member h)

/-- **Executable round trip.** -/
theorem constFunctionsExports_canonicalReadback {m : Wasm.Module} (h : ConstFunctionsExports m) :
    canonicalReadback? m = some m :=
  typeImportsMemoriesGlobalsFuncsExports_canonicalReadback (constFunctionsExports_member h)

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
