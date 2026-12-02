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
- `Endpoint.choiceRuns_of_validAt` (purity test `⊥ = false`): every
  admissible choice model of the LetCase comparator is a coherent Kleisli
  model of the class (`kleisli_region_coherent`), so endpoint validity gives
  equal compiled runs there.
- `Endpoint.validAt_iff_abortEquiv`, `Endpoint.validAt_iff_compiledValidAt`:
  under `PureInhabited`, native endpoint validity at `⊥` is exactly repaired
  equivalence (`AbortEquiv`, not native `Equiv`) of the compiled terms, and
  exactly repaired validity of the compiled derivations. Requests, pure
  calls with sum-containing results, compound inputs and constructor
  arguments are all covered by `EExpr.typed_iff`.
- `Endpoint.validAt_iff_valid`: without declared-pure primitives this is the
  existing `Endpoint.Valid` over the structural types.

Restrictions: the effect annotation is `Bool` with pure primitives at
`false`; pure results are inhabited (`PureInhabited`, implied by `PureSum`;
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

/-- Native endpoint validity at `⊥` gives equal compiled runs in every
admissible choice model. -/
theorem Endpoint.choiceRuns_of_validAt [HasEff Φ Bool] (p q : Endpoint Φ β A) (c d : Code Φ β A)
    (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region) (h : p.ValidAt false q) :
    ChoiceRuns false c.toLetCase.2 d.toLetCase.2 :=
  choiceRuns_of_validAt_proof p q c d hc hd h

/-- **Native ΛSSA validity is repaired equivalence of the compiled terms.** -/
theorem Endpoint.validAt_iff_abortEquiv [HasEff Φ Bool] (hpi : PureInhabited (α := α) (Φ := Φ) false)
    (p q : Endpoint Φ β A) (c d : Code Φ β A) (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region) :
    p.ValidAt false q ↔ AbortEquiv false Γ₀ β c.toLetCase.1 d.toLetCase.1 A :=
  ⟨fun h => EExpr.abortEquiv_of_choiceRuns hpi _ _ (p.choiceRuns_of_validAt q c d hc hd h),
    fun h => p.validAt_of_code q c d hc hd
      (LetCase.Structural.Finite.Stop.Pure.validAt_of_abortEquiv _ _ h)⟩

/-- **Native ΛSSA validity is repaired validity of the compiled LetCase.** -/
theorem Endpoint.validAt_iff_compiledValidAt [HasEff Φ Bool] (hpi : PureInhabited (α := α) (Φ := Φ) false)
    (p q : Endpoint Φ β A) (c d : Code Φ β A) (hc : c.toSSA 0 = p.region) (hd : d.toSSA 0 = q.region) :
    p.ValidAt false q ↔ LetCase.Structural.Finite.Stop.Pure.ValidAt false c.toLetCase.2 d.toLetCase.2 :=
  (p.validAt_iff_abortEquiv hpi q c d hc hd).trans (EExpr.typed_iff hpi _ _)

/-- The same at the chosen compilation of the written endpoints. -/
theorem Endpoint.validAt_iff [HasEff Φ Bool] (hpi : PureInhabited (α := α) (Φ := Φ) false)
    (p q : Endpoint Φ β A) :
    p.ValidAt false q ↔ AbortEquiv false Γ₀ β p.compile.1 q.compile.1 A :=
  p.validAt_iff_abortEquiv hpi q p.code q.code p.code_exact q.code_exact

/-- Written structured code: endpoint validity is repaired equivalence of its
own LetCase translation. -/
theorem Code.endpoint_validAt_iff [HasEff Φ Bool] (hpi : PureInhabited (α := α) (Φ := Φ) false)
    (c d : Code Φ β A) :
    c.endpoint.ValidAt false d.endpoint ↔ AbortEquiv false Γ₀ β c.toLetCase.1 d.toLetCase.1 A :=
  c.endpoint.validAt_iff_abortEquiv hpi d.endpoint c d rfl rfl

/-- Without declared-pure primitives, validity at `pe` is the existing
`Endpoint.Valid` over the structural types. -/
theorem Endpoint.validAt_iff_valid {Ψ : Type} [LetCase.Structural.Finite.Signature Ψ] {ε : Type} [HasEff Ψ ε]
    {pe : ε} (none : ∀ f : Ψ, ¬ IsPure pe f) {m : Nat} {γ : LetCase.Structural.Finite.Context m}
    {B : LetCase.Structural.Finite.Types} (p q : Endpoint Ψ γ B) : p.ValidAt pe q ↔ p.Valid q :=
  ⟨fun h _ _ _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ _ coh shared => h J M coh shared (fun f hf => (none f hf).elim),
    fun h _ _ _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ _ coh shared _ => h J M coh shared⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.Native
