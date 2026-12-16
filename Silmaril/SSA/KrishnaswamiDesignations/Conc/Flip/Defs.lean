module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Flip.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.TermPure.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LawAgree.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/Flip.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- `flip` in the machine of threads of the model. -/
noncomputable abbrev Model.flipS (I : Model 𝔸 𝒟 W) : I.Mt.Sched :=
  I.sched.ghostT (TyDen I.base)

/-- A result of `flip` is one of the two. -/
theorem Model.flipS_cases (b : I.sig.R I.flipS.ch) : b = I.flipS.l ∨ b = I.flipS.r :=
  I.flip_cases b

/-- The tree of the action `flip()`. -/
theorem act_flip (γ : I.env Γ) :
    I.act I.flip.op (I.val I.flip.unit γ) = Tree.op I.flipS.ch :=
  congrArg (fun a => I.act I.flip.op a) (I.val_flip_unit γ)

/-- The tree of the action `flip()`, for its argument as a value of a term. -/
theorem act_flip_lg (γ : I.env Γ) :
    I.act I.flip.op (I.val (Tm.lg (c := ξ) I.flip.unit) γ) = Tree.op I.flipS.ch := by
  rw [I.val_lg]
  exact act_flip _

/-- The tree of `let b = flip(); r`. -/
theorem den_flip (r : CTm T (S.etrg I.flip.op :: Γ) ξ.c l .reg) (γ : I.env Γ) :
    (CTm.op I.flip.op I.flip.unit r).den γ =
      Tree.bind (Tree.thrF (Tree.op I.flipS.ch)) ((CTm.lam r).den γ) :=
  (den_op _ r γ).trans
    (congrArg (fun t => Tree.bind (Tree.thrF t) ((CTm.lam r).den γ)) (act_flip_lg γ))

theorem supports_flip (D : Finset 𝔸) :
    Supports (↑D : Set 𝔸) (Tree.op I.flipS.ch : I.T _) :=
  fun π _ => I.flipS.smul_op π

theorem funSupports_const {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸}
    {t : T.Tr Y} (ht : Supports (↑D : Set 𝔸) t) : FunSupports (↑D : Set 𝔸) fun _ : X => t :=
  fun π hπ _ => ht π hπ

theorem supports_denD (r : CTm T Γ ξ l .reg) (γ : I.env Γ) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    Supports (↑D : Set 𝔸) (r.den γ) :=
  (CTm.supports_den r γ).mono (Finset.coe_subset.2 hD)

/-- The names known support an action at a value of the environment. -/
theorem Model.supports_actD (I : Model 𝔸 𝒟 W) (f : S.EOp) (v : Tm S .pure Γ (S.esrc f))
    (γ : I.env Γ) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    Supports (↑D : Set 𝔸) (I.act f (I.val v γ)) :=
  (supports_act (I := I.toInterpretation) v γ).mono (Finset.coe_subset.2 hD)

/-- The scrutinee of a result of `flip` that is `ιl ()`, as a value of a term. -/
theorem val_flip_scrut_lg_l (γ : I.env Γ) :
    I.val (Tm.lg (c := ξ.c) I.flip.scrut) ((γ, I.sched.l) : I.env (S.etrg I.flip.op :: Γ)) =
      Sum.inl PUnit.unit := by
  rw [I.val_lg]
  exact (congrArg (I.val I.flip.scrut) (I.cenv_c ξ γ _)).trans (I.val_flip_scrut_l _)

/-- The scrutinee of a result of `flip` that is `ιr ()`, as a value of a term. -/
theorem val_flip_scrut_lg_r (γ : I.env Γ) :
    I.val (Tm.lg (c := ξ.c) I.flip.scrut) ((γ, I.sched.r) : I.env (S.etrg I.flip.op :: Γ)) =
      Sum.inr PUnit.unit := by
  rw [I.val_lg]
  exact (congrArg (I.val I.flip.scrut) (I.cenv_c ξ γ _)).trans (I.val_flip_scrut_r _)

/-- A `case` on a result of `flip` that is `ιl ()`. -/
theorem den_case_flip_l (r₁ r₂ : CTm T (.unit :: S.etrg I.flip.op :: Γ) ξ.c.c l .reg) (γ : I.env Γ)
    :
    (CTm.case I.flip.scrut r₁ r₂).den ((γ, I.sched.l) : I.env (S.etrg I.flip.op :: Γ)) =
      r₁.den (((γ, I.sched.l), PUnit.unit) : I.env (.unit :: S.etrg I.flip.op :: Γ)) := by
  simp only [CTm.den, val_flip_scrut_lg_l (ξ := ξ) γ]

/-- A `case` on a result of `flip` that is `ιr ()`. -/
theorem den_case_flip_r (r₁ r₂ : CTm T (.unit :: S.etrg I.flip.op :: Γ) ξ.c.c l .reg) (γ : I.env Γ)
    :
    (CTm.case I.flip.scrut r₁ r₂).den ((γ, I.sched.r) : I.env (S.etrg I.flip.op :: Γ)) =
      r₂.den (((γ, I.sched.r), PUnit.unit) : I.env (.unit :: S.etrg I.flip.op :: Γ)) := by
  simp only [CTm.den, val_flip_scrut_lg_r (ξ := ξ) γ]

end Ref

end SSA.Designated
