module

public import Silmaril.SSA.IndexedKrishnaswami.Operations
public import Silmaril.SSA.Krishnaswami.Lab.SubstLemmas.Thms
public import Silmaril.SSA.Krishnaswami.EEC.SubstLemmas.Thms
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Map

/-! # Substitution through ordered expansions, including the residual case binders -/

public section

namespace SSA.Indexed

open Silmaril.Proofs.SSA.IndexedKrishnaswami

variable {S : Sig} {n : Nat}

namespace Iter

variable {Γ Ξ : Ctx S} {ε : Eff} (σ : Subst Γ Ξ)

theorem tuple_subst (A : Fin n → S.Ty)
    (x : ∀ i, Tm S ε Γ (A i)) :
    (tuple A x).subst σ = tuple A (fun i => (x i).subst σ) :=
  pack_map (P := Tm S ε Γ) (Q := Tm S ε Ξ)
    (fun t => t.subst σ) rfl (fun _ _ => rfl) A x

theorem get_subst (A : Fin n → S.Ty)
    (i : Fin n) (x : Tm S ε Γ (product.fold A)) :
    (get A i x).subst σ = get A i (x.subst σ) :=
  pick_map (P := Tm S ε Γ) (Q := Tm S ε Ξ)
    (fun t => t.subst σ) (fun _ => by simp [first, Tm.subst, Subst.lift, Tm.up, Tm.ren, Ren.wk])
    (fun _ => by simp [second, Tm.subst, Subst.lift, Tm.up]) A i x

theorem inj_subst (A : Fin n → S.Ty)
    (i : Fin n) (x : Tm S ε Γ (A i)) :
    (inj A i x).subst σ = inj A i (x.subst σ) :=
  tag_map (P := Tm S ε Γ) (Q := Tm S ε Ξ)
    (fun t => t.subst σ) (fun _ => rfl) (fun _ => rfl) A i x

theorem arms_subst {a b : S.Ty} {C : S.Ty}
    (l : Tm S ε (a :: Γ) C) (r : Tm S ε (b :: Γ) C) :
    (arms l r).subst σ.lift = arms (l.subst σ.lift) (r.subst σ.lift) := by
  change Tm.case _ (l.wk₁.subst σ.lift.lift) (r.wk₁.subst σ.lift.lift) = _
  rw [Tm.subst_wk₁, Tm.subst_wk₁]
  simp [arms, Tm.subst, Subst.lift, Tm.up]

theorem cases_subst {C : S.Ty} (A : Fin n → S.Ty)
    (v : Tm S ε Γ (sum.fold A)) (k : ∀ i, Tm S ε (A i :: Γ) C) :
    (cases A v k).subst σ = cases A (v.subst σ) (fun i => (k i).subst σ.lift) := by
  unfold cases
  exact switch_map (P := Tm S ε Γ) (P' := Tm S ε Ξ)
    (R := Tm S ε Γ C) (R' := Tm S ε Ξ C)
    (Q := fun a => Tm S ε (a :: Γ) C) (Q' := fun a => Tm S ε (a :: Ξ) C)
    (fun t => t.subst σ) (fun u => u.subst σ.lift) (fun t => t.subst σ)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (by simp [Tm.subst, Subst.lift, Tm.up]) (arms_subst σ) A v k

end Iter

namespace Lab

variable {Γ Ξ : Ctx S} {L : S.LTy} (σ : Subst Γ Ξ)

private theorem wk₁_subst {a b : S.Ty} (r : Reg S (a :: Γ) L) :
    (r.wk₁ (C := b)).subst σ.lift.lift = (r.subst σ.lift).wk₁ := by
  rw [LTm.wk₁, LTm.wk₁, LTm.subst_ren, LTm.ren_subst, ← Subst.lift_renL, ← Subst.lift_renR,
    Subst.renL_wk_lift]

theorem tuple_subst (A : Fin n → S.LTy)
    (x : ∀ i, Lbl S Γ L (A i)) :
    (tuple A x).subst σ = tuple A (fun i => (x i).subst σ) :=
  pack_map (P := Lbl S Γ L) (Q := Lbl S Ξ L)
    (fun t => t.subst σ) rfl (fun _ _ => rfl) A x

theorem get_subst (A : Fin n → S.LTy)
    (i : Fin n) (x : Lbl S Γ L (labels.fold A)) :
    (get A i x).subst σ = get A i (x.subst σ) :=
  pick_map (P := Lbl S Γ L) (Q := Lbl S Ξ L)
    (fun t => t.subst σ) (fun _ => rfl) (fun _ => rfl) A i x

theorem arms_subst {a b : S.Ty}
    (l : Reg S (a :: Γ) L) (r : Reg S (b :: Γ) L) :
    (arms l r).subst σ.lift = arms (l.subst σ.lift) (r.subst σ.lift) := by
  change LTm.case _ (l.wk₁.subst σ.lift.lift) (r.wk₁.subst σ.lift.lift) = _
  rw [wk₁_subst, wk₁_subst]
  simp [arms, Tm.subst, Subst.lift]

theorem cases_subst (A : Fin n → S.Ty)
    (v : Tm S .pure Γ (sum.fold A)) (k : ∀ i, Reg S (A i :: Γ) L) :
    (cases A v k).subst σ = cases A (v.subst σ) (fun i => (k i).subst σ.lift) := by
  unfold cases
  exact switch_map (P := Tm S .pure Γ) (P' := Tm S .pure Ξ)
    (R := Reg S Γ L) (R' := Reg S Ξ L)
    (Q := fun a => Reg S (a :: Γ) L) (Q' := fun a => Reg S (a :: Ξ) L)
    (fun t => t.subst σ) (fun u => u.subst σ.lift) (fun t => t.subst σ)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
      (by simp [LTm.subst, Tm.subst, Subst.lift]) (arms_subst σ) A v k

end Lab

namespace EEC

variable {Γ Ξ : SSA.EEC.Ctx S} {Δ : SSA.EEC.Stoup S} (σ : SSA.EEC.Subst Γ Ξ)

theorem tuple_subst (A : Fin n → SSA.EEC.VTy S.Base)
    (x : ∀ i, SSA.EEC.Val S Γ (A i)) :
    (tuple A x).subst σ = tuple A (fun i => (x i).subst σ) :=
  pack_map (P := SSA.EEC.Val S Γ) (Q := SSA.EEC.Val S Ξ)
    (fun t => t.subst σ) rfl (fun _ _ => rfl) A x

theorem get_subst (A : Fin n → SSA.EEC.VTy S.Base)
    (i : Fin n) (x : SSA.EEC.Val S Γ (product.fold A)) :
    (get A i x).subst σ = get A i (x.subst σ) :=
  pick_map (P := SSA.EEC.Val S Γ) (Q := SSA.EEC.Val S Ξ)
    (fun t => t.subst σ) (fun _ => rfl) (fun _ => rfl) A i x

theorem inj_subst (A : Fin n → SSA.EEC.VTy S.Base)
    (i : Fin n) (x : SSA.EEC.Val S Γ (A i)) :
    (inj A i x).subst σ = inj A i (x.subst σ) :=
  tag_map (P := SSA.EEC.Val S Γ) (Q := SSA.EEC.Val S Ξ)
    (fun t => t.subst σ) (fun _ => rfl) (fun _ => rfl) A i x

theorem varms_subst {a b : SSA.EEC.VTy S.Base} {C : SSA.EEC.VTy S.Base}
    (l : SSA.EEC.Val S (a :: Γ) C) (r : SSA.EEC.Val S (b :: Γ) C) :
    (varms l r).subst σ.lift = varms (l.subst σ.lift) (r.subst σ.lift) := by
  change SSA.EEC.Val.case _ (l.wk₁.subst σ.lift.lift) (r.wk₁.subst σ.lift.lift) = _
  rw [SSA.EEC.Val.wk₁_subst, SSA.EEC.Val.wk₁_subst]
  rfl

theorem vcases_subst {C : SSA.EEC.VTy S.Base} (A : Fin n → SSA.EEC.VTy S.Base)
    (v : SSA.EEC.Val S Γ (sum.fold A)) (k : ∀ i, SSA.EEC.Val S (A i :: Γ) C) :
    (vcases A v k).subst σ = vcases A (v.subst σ) (fun i => (k i).subst σ.lift) := by
  unfold vcases
  exact switch_map (P := SSA.EEC.Val S Γ) (P' := SSA.EEC.Val S Ξ)
    (R := SSA.EEC.Val S Γ C) (R' := SSA.EEC.Val S Ξ C)
    (Q := fun a => SSA.EEC.Val S (a :: Γ) C) (Q' := fun a => SSA.EEC.Val S (a :: Ξ) C)
    (fun t => t.subst σ) (fun u => u.subst σ.lift) (fun t => t.subst σ)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) rfl (varms_subst σ) A v k

theorem record_subst (A : Fin n → SSA.EEC.CTy S.Base)
    (x : ∀ i, SSA.EEC.Cmp S Γ Δ (A i)) :
    (record A x).subst σ = record A (fun i => (x i).subst σ) :=
  pack_map (P := SSA.EEC.Cmp S Γ Δ) (Q := SSA.EEC.Cmp S Ξ Δ)
    (fun t => t.subst σ) rfl (fun _ _ => rfl) A x

theorem proj_subst (A : Fin n → SSA.EEC.CTy S.Base)
    (i : Fin n) (x : SSA.EEC.Cmp S Γ Δ (withs.fold A)) :
    (proj A i x).subst σ = proj A i (x.subst σ) :=
  pick_map (P := SSA.EEC.Cmp S Γ Δ) (Q := SSA.EEC.Cmp S Ξ Δ)
    (fun t => t.subst σ) (fun _ => rfl) (fun _ => rfl) A i x

theorem inject_subst (A : Fin n → SSA.EEC.CTy S.Base)
    (i : Fin n) (x : SSA.EEC.Cmp S Γ Δ (A i)) :
    (inject A i x).subst σ = inject A i (x.subst σ) :=
  tag_map (P := SSA.EEC.Cmp S Γ Δ) (Q := SSA.EEC.Cmp S Ξ Δ)
    (fun t => t.subst σ) (fun _ => rfl) (fun _ => rfl) A i x

theorem carms_subst {a b : SSA.EEC.VTy S.Base} {C : SSA.EEC.CTy S.Base}
    (l : SSA.EEC.Cmp S (a :: Γ) Δ C) (r : SSA.EEC.Cmp S (b :: Γ) Δ C) :
    (carms l r).subst σ.lift = carms (l.subst σ.lift) (r.subst σ.lift) := by
  change SSA.EEC.Cmp.case _ (l.wk₁.subst σ.lift.lift) (r.wk₁.subst σ.lift.lift) = _
  rw [SSA.EEC.Cmp.wk₁_subst, SSA.EEC.Cmp.wk₁_subst]
  rfl

theorem ccases_subst {C : SSA.EEC.CTy S.Base} (A : Fin n → SSA.EEC.VTy S.Base)
    (v : SSA.EEC.Val S Γ (sum.fold A)) (k : ∀ i, SSA.EEC.Cmp S (A i :: Γ) Δ C) :
    (ccases A v k).subst σ = ccases A (v.subst σ) (fun i => (k i).subst σ.lift) := by
  unfold ccases
  exact switch_map (P := SSA.EEC.Val S Γ) (P' := SSA.EEC.Val S Ξ)
    (R := SSA.EEC.Cmp S Γ Δ C) (R' := SSA.EEC.Cmp S Ξ Δ C)
    (Q := fun a => SSA.EEC.Cmp S (a :: Γ) Δ C) (Q' := fun a => SSA.EEC.Cmp S (a :: Ξ) Δ C)
    (fun t => t.subst σ) (fun u => u.subst σ.lift) (fun t => t.subst σ)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) rfl (carms_subst σ) A v k

theorem matchSum_subst {C : SSA.EEC.CTy S.Base} (A : Fin n → SSA.EEC.CTy S.Base)
    (v : SSA.EEC.Cmp S Γ Δ (oplus.fold A)) (k : ∀ i, SSA.EEC.Cmp S Γ (some (A i)) C) :
    (matchSum A v k).subst σ = matchSum A (v.subst σ) (fun i => (k i).subst σ) := by
  unfold matchSum
  exact switch_map (P := SSA.EEC.Cmp S Γ Δ) (P' := SSA.EEC.Cmp S Ξ Δ)
    (R := SSA.EEC.Cmp S Γ Δ C) (R' := SSA.EEC.Cmp S Ξ Δ C)
    (Q := fun a => SSA.EEC.Cmp S Γ (some a) C) (Q' := fun a => SSA.EEC.Cmp S Ξ (some a) C)
    (fun t => t.subst σ) (fun u => u.subst σ) (fun t => t.subst σ)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) rfl (fun _ _ => rfl) A v k

end EEC
end SSA.Indexed
