module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Typed.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Model.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.Native.Typed

/-! # Outward ΛSSA validity with declared-pure primitives, reflected

The single-exit translation of outward ΛSSA endpoints to LetCase
(`Endpoint.compile`, or any exact code witness `c` with
`c.toSSA 0 = p.region`) commutes with the categorical semantics in every
model with coherent region witnesses (`Endpoint.denote_code`, and
`denote_caseIter` for the inclusion of LetCase in LetIter that `ValidAt`
uses).

- `Endpoint.validAt_of_code` (soundness, any purity test): repaired validity
  of the compiled LetCase gives native endpoint validity. The model class of
  `Endpoint.ValidAt` is that of `Stop.Pure.ValidAt` restricted to coherent
  region witnesses, so this is model inclusion.
- `Endpoint.choiceRuns_of_validAt` (any purity test): every admissible
  choice model of the LetCase comparator is a coherent Kleisli model of the
  class (`kleisli_region_coherent_any`: region coherence does not involve
  the effect annotation), so endpoint validity gives equal compiled runs
  there.
- `Endpoint.validAt_iff_abortEquiv`, `Endpoint.validAt_iff_compiledValidAt`:
  under `PureInhabited pe`, native endpoint validity at `pe` is exactly repaired
  equivalence (`AbortEquiv`, not native `Equiv`) of the compiled terms, and
  exactly repaired validity of the compiled derivations. Requests, pure
  calls with sum-containing results, compound inputs and constructor
  arguments are all covered by `EExpr.typed_iff`.
- `Endpoint.validAt_iff_valid`, `Endpoint.valid_iff_abortEquiv`,
  `Code.endpoint_valid_iff`: without declared-pure primitives this is the
  existing `Endpoint.Valid` over the structural types, which is therefore
  repaired equivalence of compiled code at every input context.

Restrictions: pure results are inhabited (`PureInhabited`, implied by `PureSum`;
avoidable `empty` is allowed); regions are outward, single-exit and acyclic.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open LetCase.LocallyNameless (AbortEquiv)
open LetCase.Structural.Reply (Γ₀)
open scoped LetCase.Structural.Finite
open LetCase.Structural.Finite.Stop.PureAtom (ChoiceRuns PureInhabited EExpr.typed_iff EExpr.abortEquiv_of_choiceRuns)

variable {α Φ : Type} [HasTy Φ (Ty α)] {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α}

/-- **Soundness.** Repaired validity of compiled exact code gives native
validity of the written endpoints, at any purity test. -/
theorem Endpoint.validAt_of_code {ε : Type} [HasEff Φ ε] {pe : ε} (p q : Endpoint Φ β A)
    (c d : Code Φ β A) (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region)
    (h : LetCase.Structural.Finite.Stop.Pure.ValidAt pe c.toLetCase.2 d.toLetCase.2) : p.ValidAt pe q :=
  validAt_of_code_proof p q c d hc hd h

/-- Native endpoint validity at any purity test gives equal compiled runs in
every admissible choice model. -/
theorem Endpoint.choiceRuns_of_validAt {ε : Type} [HasEff Φ ε] {pe : ε} (p q : Endpoint Φ β A)
    (c d : Code Φ β A) (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region) (h : p.ValidAt pe q) :
    ChoiceRuns pe c.toLetCase.2 d.toLetCase.2 :=
  choiceRuns_of_validAt_proof p q c d hc hd h

/-- **Native ΛSSA validity is repaired equivalence of the compiled terms.** -/
theorem Endpoint.validAt_iff_abortEquiv {ε : Type} [HasEff Φ ε] {pe : ε}
    (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    (p q : Endpoint Φ β A) (c d : Code Φ β A) (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region) :
    p.ValidAt pe q ↔ AbortEquiv pe Γ₀ β c.toLetCase.1 d.toLetCase.1 A :=
  ⟨fun h => EExpr.abortEquiv_of_choiceRuns hpi _ _ (p.choiceRuns_of_validAt q c d hc hd h),
    fun h => p.validAt_of_code q c d hc hd
      (LetCase.Structural.Finite.Stop.Pure.validAt_of_abortEquiv _ _ h)⟩

/-- **Native ΛSSA validity is repaired validity of the compiled LetCase.** -/
theorem Endpoint.validAt_iff_compiledValidAt {ε : Type} [HasEff Φ ε] {pe : ε}
    (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    (p q : Endpoint Φ β A) (c d : Code Φ β A) (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region) :
    p.ValidAt pe q ↔ LetCase.Structural.Finite.Stop.Pure.ValidAt pe c.toLetCase.2 d.toLetCase.2 :=
  (p.validAt_iff_abortEquiv hpi q c d hc hd).trans (EExpr.typed_iff hpi _ _)

/-- The same at the chosen compilation of the written endpoints. -/
theorem Endpoint.validAt_iff {ε : Type} [HasEff Φ ε] {pe : ε} (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    (p q : Endpoint Φ β A) :
    p.ValidAt pe q ↔ AbortEquiv pe Γ₀ β p.compile.1 q.compile.1 A :=
  p.validAt_iff_abortEquiv hpi q p.code q.code p.code_exact q.code_exact

/-- Written structured code: endpoint validity is repaired equivalence of its
own LetCase translation. -/
theorem Code.endpoint_validAt_iff {ε : Type} [HasEff Φ ε] {pe : ε} (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    (c d : Code Φ β A) :
    c.endpoint.ValidAt pe d.endpoint ↔ AbortEquiv pe Γ₀ β c.toLetCase.1 d.toLetCase.1 A :=
  c.endpoint.validAt_iff_abortEquiv hpi d.endpoint c d rfl rfl

section PureFree

variable {Ψ : Type} [LetCase.Structural.Finite.Signature Ψ] {ε : Type} [HasEff Ψ ε] {pe : ε}
  {m : Nat} {γ : LetCase.Structural.Finite.Context m} {B : LetCase.Structural.Finite.Types}

/-- Without declared-pure primitives, validity at `pe` is the existing
`Endpoint.Valid` over the structural types. -/
theorem Endpoint.validAt_iff_valid (none : ∀ f : Ψ, ¬ IsPure pe f) (p q : Endpoint Ψ γ B) :
    p.ValidAt pe q ↔ p.Valid q :=
  ⟨fun h _ _ _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ _ coh shared => h J M coh shared (fun f hf => (none f hf).elim),
    fun h _ _ _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ _ coh shared _ => h J M coh shared⟩

/-- **The existing `Endpoint.Valid` is repaired equivalence of compiled
code**, at every input context (compound slots and `empty` slots included,
unlike `Endpoint.valid_iff_compiled`, which needs a structural input context
and gives native equality there). Any effect annotation without
declared-pure primitives may be used. -/
theorem Endpoint.valid_iff_abortEquiv (none : ∀ f : Ψ, ¬ IsPure pe f) (p q : Endpoint Ψ γ B)
    (c d : Code Ψ γ B) (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region) :
    p.Valid q ↔ AbortEquiv pe Γ₀ γ c.toLetCase.1 d.toLetCase.1 B :=
  (Endpoint.validAt_iff_valid none p q).symm.trans
    (p.validAt_iff_abortEquiv (fun f hf => (none f hf).elim) q c d hc hd)

/-- Written structured code over a pure-free signature. -/
theorem Code.endpoint_valid_iff (none : ∀ f : Ψ, ¬ IsPure pe f) (c d : Code Ψ γ B) :
    c.endpoint.Valid d.endpoint ↔ AbortEquiv pe Γ₀ γ c.toLetCase.1 d.toLetCase.1 B :=
  c.endpoint.valid_iff_abortEquiv none d.endpoint c d rfl rfl

end PureFree

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
