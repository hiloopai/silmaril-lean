module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalExtension.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalAgreement.Readback
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalPolicy

@[expose] public section

/-! # Preservation of `parseSupported?` under `CanonicalPolicy.extended`

`canonicalExtends_extended` is `parseCanonical?_mono` at the extended policy; with soundness of the
extended canonical parser (`parseCanonical?_reifies`) and #8630's `supportedWith_preserves`, every
success of the legacy composition is preserved by `parseSupported?`, on all inputs.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem canonicalExtends_extended :
    CanonicalExtends (fun x => parseCanonical? x) (fun x => parseCanonical? x .extended) :=
  fun _ _ h => parseCanonical?_mono _ h

/-- **`parseSupported?` preserves every legacy success, on all inputs.** -/
theorem parseSupported?_preserves_legacy {x : Text.SExp} {m : Wasm.Module}
    (h : legacySupported? x = some m) : parseSupported? x = some m := by
  rw [parseSupported?_eq_supportedWith]
  exact supportedWith_preserves (canonicalSound_parseCanonical _) canonicalExtends_extended h

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
