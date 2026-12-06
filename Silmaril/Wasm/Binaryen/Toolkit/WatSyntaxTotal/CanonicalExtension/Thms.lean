module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalExtension.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalAgreement.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalExtension.Readback

/-! # Extending the canonical parser through `CanonicalPolicy`

The canonical parser is one kernel with an optional `CanonicalPolicy` argument whose default
`{}` is the legacy parser; `parseSupported?` uses `CanonicalPolicy.extended`, which adds the
fixed-arity `call_indirect x (type y)` and `return_call_indirect x (type y)` arms.

* **Monotonicity** (`parseCanonical?_mono` and its components): every legacy-policy success is a
  success, with the same result, under any policy. It is proved by induction on fuel over the one
  shared mutual parser match, not by comparing two parsers.
* **Preservation for all inputs** (`parseSupported?_preserves_legacy`): every success of
  `legacySupported?` (the legacy canonical parser, then the unchanged fallback) is a success of
  `parseSupported?`, with the same module. It uses #8630's `supportedWith_preserves` and
  `ModuleT` determinism.
* **Legacy rejection of the new heads** (`legacy_callIndirect_none`,
  `legacy_returnCallIndirect_none`): the legacy policy returns `none` on them for every fuel and
  tail, as the pre-policy parser did through `parseMemoryOp?` and `parseNullary?`.
-/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Text

theorem parseInstructions?_mono (q : CanonicalPolicy) {xs : List Text.SExp} {r : List Instr}
    (h : parseInstructions? xs = some r) : parseInstructions? xs q = some r :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseInstructions?_mono q h

theorem parseFunction?_mono (q : CanonicalPolicy) {x : Text.SExp} {f : Func}
    (h : parseFunction? x = some f) : parseFunction? x q = some f :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseFunction?_mono q h

theorem parseFields?_mono (q : CanonicalPolicy) {xs : List Text.SExp} {m : Wasm.Module}
    (h : parseFields? xs = some m) : parseFields? xs q = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseFields?_mono q h

theorem parseModule?_mono (q : CanonicalPolicy) {x : Text.SExp} {m : Wasm.Module}
    (h : parseModule? x = some m) : parseModule? x q = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseModule?_mono q h

/-- **Canonical-parser preservation** from the legacy policy to any policy. -/
theorem parseCanonical?_mono (q : CanonicalPolicy) {x : Text.SExp} {m : Wasm.Module}
    (h : parseCanonical? x = some m) : parseCanonical? x q = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseCanonical?_mono q h

theorem canonicalExtends_extended :
    CanonicalExtends (fun x => parseCanonical? x) (fun x => parseCanonical? x .extended) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.canonicalExtends_extended

/-- **`parseSupported?` preserves every legacy success, on all inputs.** -/
theorem parseSupported?_preserves_legacy {x : Text.SExp} {m : Wasm.Module}
    (h : legacySupported? x = some m) : parseSupported? x = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseSupported?_preserves_legacy h

theorem legacy_callIndirect_none (fuel : Nat) (t tu : Text.SExp) (rest : List Text.SExp) :
    parseInstructionsFuel? fuel (K "call_indirect" :: t :: tu :: rest) = none :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.legacy_callIndirect_none fuel t tu rest

theorem legacy_returnCallIndirect_none (fuel : Nat) (t tu : Text.SExp) (rest : List Text.SExp) :
    parseInstructionsFuel? fuel (K "return_call_indirect" :: t :: tu :: rest) = none :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.legacy_returnCallIndirect_none fuel t tu rest

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
