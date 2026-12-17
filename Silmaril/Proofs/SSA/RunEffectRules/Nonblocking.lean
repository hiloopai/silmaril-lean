module

public import Silmaril.SSA.RunJudgments.Sequence.Thms
import Silmaril.SSA.RunEffects.DetSeq.Thms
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

theorem bind_nb : BindLaw T .nb :=
  DetSeq.bindLaw he hi hw hl (fun bad => by cases bad)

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
