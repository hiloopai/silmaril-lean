module

public import Silmaril.SSA.SSAReorder.Defs
import Silmaril.SSA.Krishnaswami.Lab.Strengthen.Thms

/-! Occurrences survive renaming. Injective renamings reflect block equality. -/

public section

namespace SSA.Ord.Proofs

variable {S : Sig} {Γ Θ Δ J K : Ctx S} {A B : S.Ty}

private theorem val_fv (v : Val S Γ A) (ρ : Ren Γ Θ) (x : Var Γ B) (h : v.FV x) :
    (v.ren ρ).FV (ρ x) := by
  induction v with
  | var y => cases h; rfl
  | unit => exact h
  | pair v w ih iw => exact h.imp ih iw
  | inl v ih | inr v ih => exact ih h

private theorem tmr_fv (t : Tmr S Γ J) (κ : Ren J K) (ρ : Ren Γ Θ) (x : Var Γ B) (h : t.FV x) :
    (t.ren κ ρ).FV (ρ x) := by
  induction t generalizing Θ with
  | br _ v | abort v => exact val_fv v ρ x h
  | case v _ _ il ir =>
    exact h.imp (val_fv v ρ x) fun ht => ht.imp (il κ ρ.lift (.s x)) (ir κ ρ.lift (.s x))

theorem Blk.fv_ren (b : Blk S Γ Δ J) (κ : Ren J K) (ρ : Ren Γ Θ) (x : Var Γ B) (h : b.FV x) :
    (b.ren κ ρ).FV (ρ x) := by
  induction b generalizing Θ with
  | end_ t => exact tmr_fv t κ ρ x h
  | let_ v _ ih | pop _ v _ ih | eop _ v _ ih =>
    exact h.imp (val_fv v ρ x) (ih κ ρ.lift (.s x))
  | letpair v _ ih => exact h.imp (val_fv v ρ x) (ih κ ρ.lift.lift (.s (.s x)))

private theorem tmr_occ (t : Tmr S Γ J) (κ : Ren J K) (ρ : Ren Γ Θ) (x : Var J B)
    (h : t.Occ x) : (t.ren κ ρ).Occ (κ x) := by
  induction t generalizing Θ with
  | br y _ => obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | abort _ => exact h
  | case _ _ _ il ir => exact h.imp (il κ ρ.lift x) (ir κ ρ.lift x)

theorem Blk.occ_ren (b : Blk S Γ Δ J) (κ : Ren J K) (ρ : Ren Γ Θ) (x : Var J B)
    (h : b.Occ x) : (b.ren κ ρ).Occ (κ x) := by
  unfold Ord.Blk.Occ
  rw [Ord.Blk.tmr_ren]
  exact tmr_occ b.tmr κ _ x h

private theorem lift_inj {ρ : Ren Γ Θ} (hρ : Inj ρ) : Inj (ρ.lift (A := A)) := by
  intro C x y h
  cases x <;> cases y
  · rfl
  · cases h
  · cases h
  · exact congrArg Var.s (hρ _ _ (Var.s.inj h))

theorem appLift_inj (E : Ctx S) {ρ : Ren Γ Θ} (hρ : Inj ρ) : Inj (Ren.appLift E ρ) := by
  induction E with
  | nil => exact hρ
  | cons _ _ ih => exact lift_inj ih

-- A total inverse may not exist: the target context can contain new types.
-- Extend the port's partial inverse construction to ordinary block syntax.
private def valBack {A : S.Ty} (σ : PRen Θ Γ) : Val S Θ A → Option (Val S Γ A)
  | .var x => (σ x).map .var
  | .unit => some .unit
  | .pair v w => (valBack σ v).bind fun v' => (valBack σ w).map (.pair v')
  | .inl v => (valBack σ v).map .inl
  | .inr v => (valBack σ v).map .inr

private def tmrBack {Θ Γ : Ctx S} (μ : PRen K J) (σ : PRen Θ Γ) : Tmr S Θ K → Option (Tmr S Γ J)
  | .br x v => (μ x).bind fun x' => (valBack σ v).map (.br x')
  | .abort v => (valBack σ v).map .abort
  | .case v l r => (valBack σ v).bind fun v' =>
    (tmrBack μ σ.lift l).bind fun l' => (tmrBack μ σ.lift r).map (.case v' l')

private def blkBack {Θ Γ Δ : Ctx S} (μ : PRen K J) (σ : PRen Θ Γ) : Blk S Θ Δ K → Option (Blk S Γ Δ J)
  | .end_ t => (tmrBack μ σ t).map .end_
  | .let_ v b => (valBack σ v).bind fun v' => (blkBack μ σ.lift b).map (.let_ v')
  | .pop p v b => (valBack σ v).bind fun v' => (blkBack μ σ.lift b).map (.pop p v')
  | .eop f v b => (valBack σ v).bind fun v' => (blkBack μ σ.lift b).map (.eop f v')
  | .letpair v b => (valBack σ v).bind fun v' => (blkBack μ σ.lift.lift b).map (.letpair v')

private theorem valBack_ren {ρ : Ren Γ Θ} {σ : PRen Θ Γ} (h : PRen.Inv ρ σ) (v : Val S Γ A) :
    valBack σ (v.ren ρ) = some v := by
  induction v <;> simp_all only [Val.ren, valBack, PRen.Inv, Option.map_some, Option.bind_some]

private theorem tmrBack_ren {κ : Ren J K} {μ : PRen K J} {ρ : Ren Γ Θ} {σ : PRen Θ Γ}
    (hk : PRen.Inv κ μ) (h : PRen.Inv ρ σ) (t : Tmr S Γ J) :
    tmrBack μ σ (t.ren κ ρ) = some t := by
  induction t generalizing Θ with
  | br x _ => simp only [Tmr.ren, tmrBack, hk x, valBack_ren h, Option.bind_some, Option.map_some]
  | abort _ => simp only [Tmr.ren, tmrBack, valBack_ren h, Option.map_some]
  | case _ _ _ il ir =>
    simp only [Tmr.ren, tmrBack, valBack_ren h, il hk h.lift, ir hk h.lift,
      Option.bind_some, Option.map_some]

private theorem blkBack_ren {κ : Ren J K} {μ : PRen K J} {ρ : Ren Γ Θ} {σ : PRen Θ Γ}
    (hk : PRen.Inv κ μ) (h : PRen.Inv ρ σ) (b : Blk S Γ Δ J) :
    blkBack μ σ (b.ren κ ρ) = some b := by
  induction b generalizing Θ with
  | end_ _ => simp only [Ord.Blk.ren, blkBack, tmrBack_ren hk h, Option.map_some]
  | let_ _ _ ih | pop _ _ _ ih | eop _ _ _ ih =>
    simp only [Ord.Blk.ren, blkBack, valBack_ren h, ih hk h.lift, Option.bind_some, Option.map_some]
  | letpair _ _ ih =>
    simp only [Ord.Blk.ren, blkBack, valBack_ren h, ih hk h.lift.lift,
      Option.bind_some, Option.map_some]

private theorem back_exists {ρ : Ren Γ Θ} (hρ : Inj ρ) : ∃ σ, PRen.Inv ρ σ :=
  ⟨fun A => Function.partialInv (@ρ A), fun A x => Function.partialInv_left (@hρ A) x⟩

/-- Injective label and variable maps reflect equality, including under binders. -/
theorem Blk.ren_inj {κ : Ren J K} {ρ : Ren Γ Θ} (hκ : Inj κ) (hρ : Inj ρ)
    (v w : Blk S Γ Δ J) (h : v.ren κ ρ = w.ren κ ρ) : v = w := by
  obtain ⟨μ, hm⟩ := back_exists hκ
  obtain ⟨σ, hs⟩ := back_exists hρ
  exact Option.some.inj ((blkBack_ren hm hs v).symm.trans
    ((congrArg (blkBack μ σ) h).trans (blkBack_ren hm hs w)))

end SSA.Ord.Proofs
