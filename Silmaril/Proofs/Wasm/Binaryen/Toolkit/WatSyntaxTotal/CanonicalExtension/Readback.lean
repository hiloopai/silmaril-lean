module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalExtension.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalAgreement.Readback
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalPolicy

@[expose] public section

/-! # Preservation from the disabled to the extended policy

`canonicalExtends_extended` is `parseCanonicalWith?_mono` at `CanonicalPolicy.extended`. With
soundness of the canonical parser under every policy (`parseCanonicalWith?_reifies` only uses the
final re-render check) and #8630's `supportedWith_preserves`, every `legacySupported?` success is
an `extendedSupported?` success on all inputs. Production uses the extended policy
(`parseSupported?_eq_extendedSupported`), so every former (disabled-policy) production success is
preserved (`parseSupported?_preserves_legacy`).
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem canonicalSound_policy (p : CanonicalPolicy) :
    CanonicalSound (fun x => parseCanonicalWith? p x) :=
  fun _ _ h => parseCanonicalWith?_reifies h

theorem canonicalExtends_extended :
    CanonicalExtends (fun x => parseCanonical? x) (fun x => parseCanonicalWith? .extended x) :=
  fun _ _ h => parseCanonicalWith?_mono _ h

/-- **Every disabled-policy success is preserved by the extended policy, on all inputs.** -/
theorem extendedSupported?_preserves {x : Text.SExp} {m : Wasm.Module}
    (h : legacySupported? x = some m) : extendedSupported? x = some m :=
  supportedWith_preserves (canonicalSound_policy _) canonicalExtends_extended h

/-- Production uses the extended policy. -/
theorem parseSupported?_eq_extendedSupported : parseSupported? = extendedSupported? := by
  funext x
  rfl

/-- **Every former (disabled-policy) production success is a `parseSupported?` success, on all
inputs.** -/
theorem parseSupported?_preserves_legacy {x : Text.SExp} {m : Wasm.Module}
    (h : legacySupported? x = some m) : parseSupported? x = some m := by
  rw [parseSupported?_eq_extendedSupported]
  exact extendedSupported?_preserves h

theorem extendedSupported?_sound {x : Text.SExp} {m : Wasm.Module}
    (h : extendedSupported? x = some m) : Text.Core.ModuleT x m :=
  supportedWith_sound (canonicalSound_policy _) h

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
