module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalAgreement.Defs

@[expose] public section

/-! # The disabled-policy and extended-policy compositions

`legacySupported?` is `parseSupported?`'s composition with the disabled policy `{}`: the legacy
canonical parser, then the certified `Source.module?` fallback. `extendedSupported?` is the same
composition with `CanonicalPolicy.extended`, which adds the fixed-arity
`call_indirect x (type y)` and `return_call_indirect x (type y)` arms. `CanonicalExtension.Thms`
proves that every success of `legacySupported?` is a success, with the same module, of
`extendedSupported?`, on all inputs, and states which of the two production uses.
-/

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit

/-- `parseSupported?`'s composition with the disabled policy `{}`: the former production. -/
def legacySupported? (x : Text.SExp) : Option Wasm.Module :=
  supportedWith (fun x => Wat.parseCanonical? x) x

/-- `parseSupported?`'s composition with `CanonicalPolicy.extended`; production equals it
(`parseSupported?_eq_extendedSupported`). -/
def extendedSupported? (x : Text.SExp) : Option Wasm.Module :=
  supportedWith (fun x => Wat.parseCanonicalWith? .extended x) x

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
