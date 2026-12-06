module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalExtension.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalAgreement.Thms
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CanonicalExtension.Readback

/-! # One canonical parser kernel, a disabled and an extended policy

The canonical parser is one kernel. The chain functions `parseInstructionsFuel?`,
`parseStructuredFuel?`, `parseInstructions?`, `parseFunction?`, `parseFields?` and `parseModule?`
take a trailing optional `(p : CanonicalPolicy := {})`, and `parseCanonicalWith? p x` is the
policy-explicit top. The public `parseCanonical? x := parseCanonicalWith? {} x` keeps its
original signature. The default `{}` disables every feature; `CanonicalPolicy.extended` enables
the fixed-arity `call_indirect x (type y)` and `return_call_indirect x (type y)` arms.
Production (`parseSupported?`) uses `parseCanonicalWith? .extended`
(`parseSupported?_eq_extendedSupported`); every former (disabled-policy) production success is
preserved (`parseSupported?_preserves_legacy`).

* **Monotonicity** (`parseCanonicalWith?_mono` and its components): every disabled-policy success
  is a success, with the same result, under any policy. It is proved by induction on fuel over the
  one shared mutual parser match.
* **Preservation for all inputs** (`extendedSupported?_preserves`): every success of
  `legacySupported?` (the disabled policy, then the unchanged fallback) is a success, with the
  same module, of `extendedSupported?` (the extended policy, then the same fallback). It uses
  `canonicalExtends_extended`, soundness under every policy (`canonicalSound_policy`), #8630's
  `supportedWith_preserves` and `ModuleT` determinism.
* **Disabled-policy rejection of the new heads** (`callIndirect_head_none`,
  `returnCallIndirect_head_none`), for every fuel and every tail, including no operands.

**Theorem versus evidence.** Every statement above is about the two policies of **this** kernel.
None equates code across commits. Separately, as **evidence rather than a theorem of this tree**,
the two rejection statements, with the same names, were checked against the unmodified
canonical parser in the commit before the kernel change (base `9e03db79`).

**Type change for higher-order clients.** The six chain functions' types gain the optional
binder (e.g. `parseFields? : List SExp → (p : CanonicalPolicy := {}) → Option Module`).
First-order calls are unchanged, and value uses (`.bind parseFields?`) elaborate to the default.
A client that ascribes one of these constants a type without the binder, or partially applies it
expecting the old arity, sees the new type. `parseCanonical?`, `parseSupported?` and the
soundness theorems keep their exact signatures.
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

/-- **Canonical-parser monotonicity** from the disabled policy to any policy. -/
theorem parseCanonicalWith?_mono (q : CanonicalPolicy) {x : Text.SExp} {m : Wasm.Module}
    (h : parseCanonical? x = some m) : parseCanonicalWith? q x = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseCanonicalWith?_mono q h

/-- The canonical parser is sound under every policy. -/
theorem canonicalSound_policy (p : CanonicalPolicy) :
    CanonicalSound (fun x => parseCanonicalWith? p x) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.canonicalSound_policy p

theorem canonicalExtends_extended :
    CanonicalExtends (fun x => parseCanonical? x) (fun x => parseCanonicalWith? .extended x) :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.canonicalExtends_extended

/-- **Every disabled-policy success is preserved by the extended policy, on all inputs.** -/
theorem extendedSupported?_preserves {x : Text.SExp} {m : Wasm.Module}
    (h : legacySupported? x = some m) : extendedSupported? x = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.extendedSupported?_preserves h

/-- Production uses the extended policy. -/
theorem parseSupported?_eq_extendedSupported : parseSupported? = extendedSupported? :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseSupported?_eq_extendedSupported

/-- **Every former (disabled-policy) production success is a `parseSupported?` success, on all
inputs.** -/
theorem parseSupported?_preserves_legacy {x : Text.SExp} {m : Wasm.Module}
    (h : legacySupported? x = some m) : parseSupported? x = some m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.parseSupported?_preserves_legacy h

theorem extendedSupported?_sound {x : Text.SExp} {m : Wasm.Module}
    (h : extendedSupported? x = some m) : Text.Core.ModuleT x m :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.extendedSupported?_sound h

/-- Disabled policy: a `call_indirect` head is rejected for every fuel and every tail. -/
theorem callIndirect_head_none (fuel : Nat) (xs : List Text.SExp) :
    parseInstructionsFuel? fuel (K "call_indirect" :: xs) = none :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.callIndirect_head_none fuel xs

/-- Disabled policy: a `return_call_indirect` head is rejected for every fuel and every tail. -/
theorem returnCallIndirect_head_none (fuel : Nat) (xs : List Text.SExp) :
    parseInstructionsFuel? fuel (K "return_call_indirect" :: xs) = none :=
  Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.returnCallIndirect_head_none fuel xs

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
