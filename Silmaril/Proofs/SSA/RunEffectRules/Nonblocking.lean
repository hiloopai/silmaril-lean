module

public import Silmaril.SSA.RunJudgments.Sequence.Thms
public import Silmaril.SSA.KrishnaswamiEffectGen.Conc.EffOrderFix.Thms
public import Silmaril.SSA.RunJudgments.Iteration.Defs
public import Silmaril.SSA.KrishnaswamiRunEffects.Compatibility.Thms

/-! Adapt Neel Krishnaswami's composition laws to the typed tests.
The names post records the known part at each reentry. -/

public section

namespace SSA.RunEffects.Judgment.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg A W] {I : Model A 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (hw : NomSepAlg.W1 A W) (hl : ∀ a, I.mach.LocalAct a)
include he hi hw hl

/-- Model-wide sequencing specializes to the local typed law.
No extra premise is used at ro or nb. -/
theorem bind_model {π : Pred} (det : π = .det → SSA.SC.DetSeq T) : BindLaw T π := by
  intro X Y nx ny c d D p Mid known support v eff next
  have valid : Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c d) p :=
    Pool.ValidRuns.bind hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
      (Model.mt_noInvent hi hw) T.sem_smul support (Finset.Subset.refl D) (v.names hw)
      fun K x r incl hx hr => (next K x r incl (supp_subset (Tree.supports_of_ret hx)) hr.2 hr.1).1
  rw [Reserved.unitR_eq] at eff ⊢
  refine SSA.SC.unitR_bind he hi hw hl det support (Finset.Subset.refl D) known v eff ?_ valid
  rintro K x r incl hx hr ⟨_, _, mem⟩
  rw [← Reserved.unitR_eq]
  exact (next K x r incl (supp_subset (Tree.supports_of_ret hx)) hr mem).2

theorem bind_nb : BindLaw T .nb := by
  exact bind_model he hi hw hl (fun bad => by cases bad)

/-- Krishnaswami's NbR.dagger on the invariant that records each part's support. -/
theorem iter_nb : IterLaw T .nb := by
  intro X Y nx ny c s J support body D x p sd hx hp mem
  refine Pool.NbR.dagger hw (Model.mt_persAct hl hw) (Model.mt_equivariant he)
    (Model.mt_noInvent hi hw) T.sem_smul (J := Machine.namesPost J)
    (fun _ _ h => monotone_namesPost J h) support ?_ ?_ sd (SSA.Ref.supports_ret_of hx) ⟨mem, hp⟩
  · intro K a r inc ha hm
    have h := body K a r inc (supp_subset (Tree.supports_of_ret ha)) hm.2 hm.1
    refine (h.1.names hw).conseq ?_ (fun _ => subset_rfl)
    rintro _ ⟨z, _⟩ ⟨hv, hr⟩
    cases z with
    | inl _ => exact hv
    | inr _ => exact ⟨hv, hr⟩
  · intro K a r inc ha hm
    exact (body K a r inc (supp_subset (Tree.supports_of_ret ha)) hm.2 hm.1).2

omit he hi hl in
/-- The analogous implication for the author's determinacy hypothesis. -/
theorem iter_det (law : SSA.SC.DetLoop T) : IterLaw T .det := by
  intro X Y nx ny c s J support body D x p sd hx hp mem
  refine law (J := Machine.namesPost J)
    (fun _ _ h => monotone_namesPost J h) support ?_ ?_ sd (SSA.Ref.supports_ret_of hx) ⟨mem, hp⟩
  · intro K a r inc ha hm
    have h := body K a r inc (supp_subset (Tree.supports_of_ret ha)) hm.2 hm.1
    refine (h.1.names hw).conseq ?_ (fun _ => subset_rfl)
    rintro _ ⟨z, _⟩ ⟨hv, hr⟩
    cases z with
    | inl _ => exact hv
    | inr _ => exact ⟨hv, hr⟩
  · intro K a r inc ha hm
    exact (body K a r inc (supp_subset (Tree.supports_of_ret ha)) hm.2 hm.1).2

end SSA.RunEffects.Judgment.Proofs
