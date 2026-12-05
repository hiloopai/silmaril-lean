module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Reflect.Thms
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Normalization.Thms
public import Silmaril.SSA.Isotope.LetIter.AbortSequence.Thms

/-! # Proofs: observed one-step simulations give loop equations -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.Structural.Finite.Stop.PureAtom (PureInhabited)
open LetIter.LocallyNameless renaming Tm → ITm

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
  {n : Nat} {β : BoundCtx (Ty α) n}

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LHasType" => LetCase.LocallyNameless.HasType Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "IHasType" => LetIter.LocallyNameless.HasType Φ (Ctx.nil : Ctx Empty (Ty α))

theorem stepL_hasType {b h : LTm (n + 1)} {A X B : Ty α}
    (hb : LHasType (β.snoc A) b (.coprod B A)) (hh : LHasType (β.snoc A) h X) :
    LHasType (β.snoc A) (stepL b h) (.coprod B X) :=
  .case hb (.inl .bv) (.inr hh.underBinder)

theorem stepR_hasType {d h : LTm (n + 1)} {A X B : Ty α}
    (hd : LHasType (β.snoc X) d (.coprod B X)) (hh : LHasType (β.snoc A) h X) :
    LHasType (β.snoc A) (stepR d h) (.coprod B X) :=
  (hd.underBinder (X := A)).instantiate hh

open LetCase.Structural.Finite.Stop.PureAtom (Choice ChoiceTotal choiceModel mrun) in
/-- Loop-free terms observe their LetCase runs. -/
theorem obsRuns_of_mrun_proof {t u : LTm n} {A : Ty α}
    (dt : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β t A)
    (du : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β u A)
    (h : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ, mrun (choiceModel pe ch) dt ρ = mrun (choiceModel pe ch) du ρ) :
    ObsRuns pe β (Morphism.CaseIter.embed t) (Morphism.CaseIter.embed u) A :=
  (obsRuns_iff_irun (Morphism.CaseIter.derivation dt) (Morphism.CaseIter.derivation du)).mpr fun ch htot ρ _ =>
    (Morphism.CaseIter.denote_derivation _ _ dt _ ρ).trans
      ((h ch htot ρ).trans (Morphism.CaseIter.denote_derivation _ _ du _ ρ).symm)

/-- Observationally equal loop-free terms are `AbortEquiv` as LetIter terms. -/
theorem embed_abortEquiv_of_obsRuns_proof [DecidableEq α] (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    {t u : LTm n} {A : Ty α} (ht : LHasType β t A) (hu : LHasType β u A)
    (h : ObsRuns pe β (Morphism.CaseIter.embed t) (Morphism.CaseIter.embed u) A) :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β
      (Morphism.CaseIter.embed t) (Morphism.CaseIter.embed u) A := by
  obtain ⟨dt⟩ := LetCase.LocallyNameless.Derivation.ofHasType ht
  obtain ⟨du⟩ := LetCase.LocallyNameless.Derivation.ofHasType hu
  exact (abortEquiv_iff_obsRuns_of_unfold hpi (Morphism.CaseIter.derivation dt) (Morphism.CaseIter.derivation du)
    dt du (.refl (Morphism.CaseIter.embed_hasType ht)) (.refl (Morphism.CaseIter.embed_hasType hu))).mpr h

/-- **Observed simulation.** -/
theorem iter_abortEquiv_of_obsStep_proof [DecidableEq α] (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    {a : ITm Empty Φ n} {b h d : LTm (n + 1)} {A X B : Ty α}
    (ha : IHasType β a A) (hb : LHasType (β.snoc A) b (.coprod B A))
    (hh : LHasType (β.snoc A) h X) (hp : LetCase.LocallyNameless.Pure pe h)
    (hd : LHasType (β.snoc X) d (.coprod B X))
    (sq : ObsRuns pe (β.snoc A) (Morphism.CaseIter.embed (stepL b h)) (Morphism.CaseIter.embed (stepR d h))
      (.coprod B X)) :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β
      (.iter a (Morphism.CaseIter.embed b))
      (.iter (.let₁ a (Morphism.CaseIter.embed h)) (Morphism.CaseIter.embed d)) B := by
  have e := embed_abortEquiv_of_obsRuns_proof hpi (stepL_hasType hb hh) (stepR_hasType hd hh) sq
  simp only [stepL, stepR, Morphism.CaseIter.embed, Morphism.CaseIter.embed_instantiate,
    Morphism.CaseIter.embed_underBinder] at e
  exact LetIter.LocallyNameless.AbortNormalization.repaired_uniformity ha (Morphism.CaseIter.embed_hasType hh)
    (Morphism.CaseIter.embed_pure hp) (Morphism.CaseIter.embed_hasType hb) (Morphism.CaseIter.embed_hasType hd) e

/-- **Observed common quotient.** -/
theorem iter_abortEquiv_of_obsQuotient_proof [DecidableEq α] (hpi : PureInhabited (α := α) (Φ := Φ) pe)
    {a a' : LTm n} {b q b' q' d : LTm (n + 1)} {A A' X B : Ty α}
    (ha : LHasType β a A) (ha' : LHasType β a' A')
    (hb : LHasType (β.snoc A) b (.coprod B A)) (hb' : LHasType (β.snoc A') b' (.coprod B A'))
    (hq : LHasType (β.snoc A) q X) (hq' : LHasType (β.snoc A') q' X)
    (hp : LetCase.LocallyNameless.Pure pe q) (hp' : LetCase.LocallyNameless.Pure pe q')
    (hd : LHasType (β.snoc X) d (.coprod B X))
    (sq : ObsRuns pe (β.snoc A) (Morphism.CaseIter.embed (stepL b q)) (Morphism.CaseIter.embed (stepR d q))
      (.coprod B X))
    (sq' : ObsRuns pe (β.snoc A') (Morphism.CaseIter.embed (stepL b' q')) (Morphism.CaseIter.embed (stepR d q'))
      (.coprod B X))
    (start : ObsRuns pe β (Morphism.CaseIter.embed (.let₁ a q)) (Morphism.CaseIter.embed (.let₁ a' q')) X) :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β
      (.iter (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b))
      (.iter (Morphism.CaseIter.embed a') (Morphism.CaseIter.embed b')) B := by
  have e₁ := iter_abortEquiv_of_obsStep_proof hpi (Morphism.CaseIter.embed_hasType ha) hb hq hp hd sq
  have e₂ := iter_abortEquiv_of_obsStep_proof hpi (Morphism.CaseIter.embed_hasType ha') hb' hq' hp' hd sq'
  have e₀ := embed_abortEquiv_of_obsRuns_proof hpi (.let₁ ha hq) (.let₁ ha' hq') start
  have e₃ : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) β
      (.iter (.let₁ (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed q)) (Morphism.CaseIter.embed d))
      (.iter (.let₁ (Morphism.CaseIter.embed a') (Morphism.CaseIter.embed q')) (Morphism.CaseIter.embed d)) B :=
    .iter e₀ (.equiv (.refl (Morphism.CaseIter.embed_hasType hd)))
  exact e₁.trans (e₃.trans e₂.symm)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
