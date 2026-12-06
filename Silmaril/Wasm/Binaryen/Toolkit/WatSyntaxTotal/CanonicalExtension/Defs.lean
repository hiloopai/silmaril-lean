module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalAgreement.Defs

@[expose] public section

/-! # The legacy composition

`legacySupported?` is `parseSupported?` with the legacy canonical policy, i.e. `parseSupported?`
as it was before `CanonicalPolicy` existed: the legacy canonical parser, then the unchanged
`Source.module?` fallback. `CanonicalExtension.Thms` proves that every success of it is a success,
with the same module, of today's `parseSupported?`, on all inputs.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit

/-- `parseSupported?` with the legacy canonical policy. -/
def legacySupported? (x : Text.SExp) : Option Wasm.Module :=
  supportedWith (fun x => Wat.parseCanonical? x) x

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
