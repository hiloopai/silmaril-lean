module

public import Silmaril.SSA.IndexedKrishnaswami.Laws
public import Silmaril.SSA.Krishnaswami.Iter.Derived.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Derived.Thms
public import Silmaril.SSA.Krishnaswami.EEC.Derived.Thms
public import Silmaril.Proofs.SSA.IndexedKrishnaswami.Sums

/-! Binary η in the continuation context supplies η for an arbitrary ordered switch. -/

public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami.Elimination

open _root_.SSA SSA.Indexed

section Switch

variable {α R : Type} {c : Connective α} {P Q : α → Type}
  (s : Switch c P Q R) (q : ∀ {a}, Q a → Q a → Prop)
  (l : ∀ {a b}, Q (c.join a b) → Q a) (r : ∀ {a b}, Q (c.join a b) → Q b)

private theorem pack_pick
    (refl : ∀ {a} (x : Q a), q x x)
    (trans : ∀ {a} {x y z : Q a}, q x y → q y z → q x z)
    (congr : ∀ {a b} {y z : Q b} (x : Q a), q y z → q (s.arms x y) (s.arms x z))
    (eta : ∀ {a b} (k : Q (c.join a b)), q (s.arms (l k) (r k)) k) :
    ∀ {n} (A : Fin (n + 1) → α) (k : Q (c.fold A)),
      q (c.pack s.nil s.arms A (fun i => c.pick l r A i k)) k
  | 0, _, k => refl k
  | _ + 1, A, k =>
      trans (congr (l k) (pack_pick refl trans congr eta (fun i => A i.succ) (r k))) (eta k)

private theorem reconstruct
    (refl : ∀ {a} (x : Q a), q x x)
    (trans : ∀ {a} {x y z : Q a}, q x y → q y z → q x z)
    (arms : ∀ {a b} {y z : Q b} (x : Q a), q y z → q (s.arms x y) (s.arms x z))
    (eta : ∀ {a b} (k : Q (c.join a b)), q (s.arms (l k) (r k)) k)
    (split : ∀ {a b} {y z : Q b} (v : P (c.join a b)) (x : Q a),
      q y z → s.rel (s.split v x y) (s.split v x z))
    (h₀ : ∀ (v : P c.empty) (k : Q c.empty), s.rel (s.abort v) (s.run v k))
    (h₂ : ∀ {a b} (v : P (c.join a b)) (k : Q (c.join a b)), s.rel (s.split v (l k) (r k)) (s.run v k)) :
    ∀ {n} (A : Fin n → α) (v : P (c.fold A)) (k : Q (c.fold A)),
      s.rel (c.switch s.abort s.one s.split s.nil s.arms A v (fun i => c.pick l r A i k)) (s.run v k)
  | 0, _, v, k => h₀ v k
  | 1, _, v, k => s.beta v k
  | _ + 2, A, v, k => s.trans (split v (l k)
      (pack_pick s q l r refl trans arms eta (fun i => A i.succ) (r k))) (h₂ v k)

private theorem pick_eq
    (branch : ∀ {n} (A : Fin n → α) (i : Fin n), Q (c.fold A) → Q (A i))
    (one : ∀ (A : Fin 1 → α) k, branch A 0 k = k)
    (head : ∀ {n} (A : Fin (n + 2) → α) k, branch A 0 k = l k)
    (tail : ∀ {n} (A : Fin (n + 2) → α) (i : Fin (n + 1)) k,
      branch (fun j => A j.succ) i (r k) = branch A i.succ k) :
    ∀ {n} (A : Fin n → α) (i : Fin n) (k : Q (c.fold A)), c.pick l r A i k = branch A i k
  | 0, _, i, _ => Fin.elim0 i
  | 1, A, i, k => Fin.cases (one A k).symm (fun j => Fin.elim0 j) i
  | _ + 2, A, i, k => Fin.cases (head A k).symm (fun j =>
      (pick_eq branch one head tail (fun a => A a.succ) j (r k)).trans (tail A j k)) i

end Switch

variable {S : Sig} {Γ : Ctx S} {L : S.LTy} {C : S.Ty} {n : Nat}

private theorem right_comp {a b e : S.Ty} (v : Tm S .pure (e :: Γ) b) :
    (Subst.wk.cons (.inr (.var .z) : Tm S .pure (b :: Γ) (.sum a b))).comp (Subst.wk.cons v) =
      Subst.wk.cons (.inr v) := by
  funext t x
  cases x <;> simp [Subst.comp, Subst.cons, Subst.wk, Tm.subst]

private theorem pick_tm {ε} (A : Fin n → S.Ty) (i : Fin n) (k : Tm S ε (sum.fold A :: Γ) C) :
    sum.pick (P := fun a => Tm S ε (a :: Γ) C) (fun k => k.substTop (.inl (.var .z)))
      (fun k => k.substTop (.inr (.var .z))) A i k = k.substTop (Iter.inj A i (.var .z)) := by
  apply pick_eq (Q := fun a => Tm S ε (a :: Γ) C) _ _
    (fun B j t => t.substTop (Iter.inj B j (.var .z))) (fun _ t => t.substTop_var) (fun _ _ => rfl)
  intro m B j t
  rw [Tm.substTop, Tm.substTop, Tm.subst_subst, right_comp]
  rfl

theorem strict_eta (A : Fin n → S.Ty) (v : Tm S .imp Γ (sum.fold A))
    (k : Tm S .imp (sum.fold A :: Γ) C) :
    Eqv (Iter.cases A v (fun i => k.substTop (Iter.inj A i (.var .z)))) (.let_ v k) := by
  simp only [← pick_tm]
  exact reconstruct strictSwitch (fun x y => Eqv x y)
    (fun t => t.substTop (.inl (.var .z))) (fun t => t.substTop (.inr (.var .z)))
    Eqv.refl Eqv.trans (fun _ h => .case_congr (.refl _) (.refl _) h.wk₁) Eqv.case_eta_var
    (fun _ _ h => .case_congr (.refl _) (.refl _) h)
    (fun t e => (Eqv.abort_bind t).trans (.let_congr (.refl t) (Eqv.zero_eta_var e).symm))
    (fun t e => (Eqv.case_bind t _ _).trans (.let_congr (.refl t) (Eqv.case_eta_var e))) A v k

private theorem pure_arms {a b : S.Ty} (k : Tm S .pure (.sum a b :: Γ) C) :
    VEqv (Iter.arms (k.substTop (.inl (.var .z))) (k.substTop (.inr (.var .z)))) k := by
  have h := VEqv.case_eta (.var .z) k.wk₁
  rw [Tm.wk₁_subst₁_var] at h
  simpa only [Iter.arms, Tm.wk₁, Tm.ren_substTop, Tm.ren, Ren.lift] using h

theorem pure_eta (A : Fin n → S.Ty) (v : Tm S .pure Γ (sum.fold A))
    (k : Tm S .pure (sum.fold A :: Γ) C) :
    VEqv (Iter.cases A v (fun i => k.substTop (Iter.inj A i (.var .z)))) (k.subst₁ v) := by
  simp only [← pick_tm]
  exact reconstruct pureSwitch (fun x y => VEqv x y)
    (fun t => t.substTop (.inl (.var .z))) (fun t => t.substTop (.inr (.var .z)))
    VEqv.refl VEqv.trans (fun _ h => .case_congr (.refl _) (.refl _) (h.ren _)) pure_arms
    (fun _ _ h => .case_congr (.refl _) (.refl _) h) VEqv.zero_eta VEqv.case_eta A v k

private theorem pick_reg (A : Fin n → S.Ty) (i : Fin n) (k : Reg S (sum.fold A :: Γ) L) :
    sum.pick (P := fun a => Reg S (a :: Γ) L) (fun k => k.substTop (.inl (.var .z)))
      (fun k => k.substTop (.inr (.var .z))) A i k = k.substTop (Iter.inj A i (.var .z)) := by
  apply pick_eq (Q := fun a => Reg S (a :: Γ) L) _ _
    (fun B j t => t.substTop (Iter.inj B j (.var .z))) (fun _ t => t.substTop_var) (fun _ _ => rfl)
  intro m B j t
  rw [LTm.substTop, LTm.substTop, LTm.subst_subst, right_comp]
  rfl

private theorem lab_arms {a b : S.Ty} (k : Reg S (.sum a b :: Γ) L) :
    LEqv (Lab.arms (k.substTop (.inl (.var .z))) (k.substTop (.inr (.var .z)))) k := by
  have h := LEqv.case_eta (.var .z) k.wk₁
  rw [LTm.wk₁_subst₁_var] at h
  simpa only [Lab.arms, LTm.wk₁, LTm.ren_substTop, Tm.ren, Ren.lift] using h

theorem lab_pack_eta (A : Fin n → S.Ty) (k : Reg S (sum.fold A :: Γ) L) :
    LEqv (sum.pack (P := fun a => Reg S (a :: Γ) L) (.abort (.var .z)) Lab.arms A
      (fun i => k.substTop (Iter.inj A i (.var .z)))) k := by
  cases n with
  | zero =>
    have h := LEqv.zero_eta (.var .z) k.wk₁
    exact (LTm.wk₁_subst₁_var k) ▸ h
  | succ n =>
    simp only [← pick_reg]
    exact pack_pick labSwitch (fun x y => LEqv x y)
      (fun t => t.substTop (.inl (.var .z))) (fun t => t.substTop (.inr (.var .z)))
      LEqv.refl LEqv.trans (fun _ h => .case_congr (.refl _) (.refl _) h.wk₁) lab_arms A k

theorem lab_eta (A : Fin n → S.Ty) (v : Tm S .pure Γ (sum.fold A)) (k : Reg S (sum.fold A :: Γ) L) :
    LEqv (Lab.cases A v (fun i => k.substTop (Iter.inj A i (.var .z)))) (k.subst₁ v) := by
  simp only [← pick_reg]
  exact reconstruct labSwitch (fun x y => LEqv x y)
    (fun t => t.substTop (.inl (.var .z))) (fun t => t.substTop (.inr (.var .z)))
    LEqv.refl LEqv.trans (fun _ h => .case_congr (.refl _) (.refl _) h.wk₁) lab_arms
    (fun _ _ h => .case_congr (.refl _) (.refl _) h) LEqv.zero_eta LEqv.case_eta A v k

open SSA.EEC (Val Cmp VTy VEq CEq)
open SSA.Indexed.EEC (oplus inject matchSum)

variable {Ξ : SSA.EEC.Ctx S} {Δ : SSA.EEC.Stoup S} {X : VTy S.Base}
  {Y : SSA.EEC.CTy S.Base} (U : SSA.EEC.Side S)

private theorem pick_comp (A : Fin n → SSA.EEC.CTy S.Base) (i : Fin n)
    (k : Cmp S Ξ (some (oplus.fold A)) Y) :
    oplus.pick (P := fun a => Cmp S Ξ (some a) Y)
      (fun t => t.ssubst (.inl .stoup)) (fun t => t.ssubst (.inr .stoup)) A i k =
      k.ssubst (inject A i .stoup) := by
  apply pick_eq (Q := fun a => Cmp S Ξ (some a) Y) _ _
    (fun B j t => t.ssubst (inject B j .stoup)) (fun _ t => t.ssubst_stoup) (fun _ _ => rfl)
  intro m B j t
  rw [Cmp.ssubst_ssubst]
  simp only [Cmp.ssubst]
  rfl

theorem comp_eta (A : Fin n → SSA.EEC.CTy S.Base) (v : Cmp S Ξ Δ (oplus.fold A))
    (k : Cmp S Ξ (some (oplus.fold A)) Y) :
    CEq U (matchSum A v (fun i => k.ssubst (inject A i .stoup))) (k.ssubst v) := by
  simp only [← pick_comp]
  exact reconstruct (compSwitch U) (fun x y => CEq U x y)
    (fun t => t.ssubst (.inl .stoup)) (fun t => t.ssubst (.inr .stoup))
    CEq.refl CEq.trans (fun _ h => .match_congr (.refl _) (.refl _) h)
    (fun t => by simpa only [compSwitch, Cmp.ssubst_stoup] using CEq.match_eta (U := U) .stoup t)
    (fun _ _ h => .match_congr (.refl _) (.refl _) h) CEq.empty_eta CEq.match_eta A v k

private theorem right_comp_eec {a b e : VTy S.Base} (v : Val S (e :: Ξ) b) :
    (SSA.EEC.Subst.wk.cons (.inr (.var .z) : Val S (b :: Ξ) (.sum a b))).comp (SSA.EEC.Subst.wk.cons v) =
      SSA.EEC.Subst.wk.cons (.inr v) := by
  funext t x
  cases x <;> rfl

-- Strengthen the induction to every renaming of the outer context.
-- This avoids assuming that the uniformity side condition is stable.

private theorem pick_val (A : Fin n → VTy S.Base) (i : Fin n)
    (k : Val S (Indexed.EEC.sum.fold A :: Ξ) X) :
    Indexed.EEC.sum.pick (P := fun a => Val S (a :: Ξ) X) (fun t => t.substTop (.inl (.var .z)))
      (fun t => t.substTop (.inr (.var .z))) A i k = k.substTop (Indexed.EEC.inj A i (.var .z)) := by
  apply pick_eq (Q := fun a => Val S (a :: Ξ) X) _ _
    (fun B j t => t.substTop (Indexed.EEC.inj B j (.var .z))) (fun _ t => t.substTop_var) (fun _ _ => rfl)
  intro m B j t
  rw [Val.substTop, Val.substTop, Val.subst_subst, right_comp_eec]
  rfl

private theorem val_arms {a b : VTy S.Base} (k : Val S (.sum a b :: Ξ) X) :
    VEq U (Indexed.EEC.varms (k.substTop (.inl (.var .z))) (k.substTop (.inr (.var .z)))) k := by
  have h := VEq.case_eta (U := U) (.var .z) k.wk₁
  rw [Val.wk₁_subst₁_var] at h
  simpa only [Indexed.EEC.varms, Val.wk₁, Val.substTop_ren, Val.ren, SSA.EEC.Ren.lift] using h

theorem val_eta (A : Fin n → VTy S.Base) (v : Val S Ξ (Indexed.EEC.sum.fold A))
    (k : Val S (Indexed.EEC.sum.fold A :: Ξ) X) :
    VEq U (Indexed.EEC.vcases A v (fun i => k.substTop (Indexed.EEC.inj A i (.var .z)))) (k.subst₁ v) := by
  simp only [← pick_val]
  refine reconstruct (valSwitch U)
    (fun x y => ∀ Ξ' (ρ : SSA.EEC.Ren Ξ Ξ'), VEq U (x.ren ρ.lift) (y.ren ρ.lift))
    (fun t => t.substTop (.inl (.var .z))) (fun t => t.substTop (.inr (.var .z)))
    (fun _ _ _ => .refl _) (fun h g _ ρ => (h _ ρ).trans (g _ ρ)) ?_ ?_ ?_
    VEq.zero_eta VEq.case_eta A v k
  · intro a b y z x h Ξ' ρ
    have e := h _ (ρ.comp (SSA.EEC.Ren.wk (A := .sum a b)))
    rw [SSA.EEC.Ren.lift_comp, ← Val.ren_ren, ← Val.ren_ren] at e
    simp only [valSwitch, Indexed.EEC.varms, Val.ren, Val.wk₁_ren]
    exact .case_congr (.refl _) (.refl _) e
  · intro a b t Ξ' ρ
    simpa only [valSwitch, Indexed.EEC.varms, Val.ren, Val.wk₁_ren, Val.substTop_ren,
      Val.ren, SSA.EEC.Ren.lift] using val_arms U (t.ren ρ.lift)
  · intro a b y z w x h
    have e := h _ (SSA.EEC.Ren.id Ξ)
    rw [SSA.EEC.Ren.lift_id, Val.ren_id, Val.ren_id] at e
    exact .case_congr (.refl _) (.refl _) e

private theorem pick_cmp (A : Fin n → VTy S.Base) (i : Fin n)
    (k : Cmp S (Indexed.EEC.sum.fold A :: Ξ) Δ Y) :
    Indexed.EEC.sum.pick (P := fun a => Cmp S (a :: Ξ) Δ Y) (fun t => t.substTop (.inl (.var .z)))
      (fun t => t.substTop (.inr (.var .z))) A i k = k.substTop (Indexed.EEC.inj A i (.var .z)) := by
  apply pick_eq (Q := fun a => Cmp S (a :: Ξ) Δ Y) _ _
    (fun B j t => t.substTop (Indexed.EEC.inj B j (.var .z))) (fun _ t => t.substTop_var) (fun _ _ => rfl)
  intro m B j t
  rw [Cmp.substTop, Cmp.substTop, Cmp.subst_subst, right_comp_eec]
  rfl

private theorem cmp_arms {a b : VTy S.Base} (k : Cmp S (.sum a b :: Ξ) Δ Y) :
    CEq U (Indexed.EEC.carms (k.substTop (.inl (.var .z))) (k.substTop (.inr (.var .z)))) k := by
  have h := CEq.case_eta (U := U) (.var .z) k.wk₁
  rw [Cmp.wk₁_subst₁_var] at h
  simpa only [Indexed.EEC.carms, Cmp.wk₁, Cmp.substTop_ren, Val.ren, SSA.EEC.Ren.lift] using h

theorem cmp_eta (A : Fin n → VTy S.Base) (v : Val S Ξ (Indexed.EEC.sum.fold A))
    (k : Cmp S (Indexed.EEC.sum.fold A :: Ξ) Δ Y) :
    CEq U (Indexed.EEC.ccases A v (fun i => k.substTop (Indexed.EEC.inj A i (.var .z)))) (k.subst₁ v) := by
  simp only [← pick_cmp]
  refine reconstruct (cmpSwitch U)
    (fun x y => ∀ Ξ' (ρ : SSA.EEC.Ren Ξ Ξ'), CEq U (x.ren ρ.lift) (y.ren ρ.lift))
    (fun t => t.substTop (.inl (.var .z))) (fun t => t.substTop (.inr (.var .z)))
    (fun _ _ _ => .refl _) (fun h g _ ρ => (h _ ρ).trans (g _ ρ)) ?_ ?_ ?_
    CEq.zero_eta CEq.case_eta A v k
  · intro a b y z x h Ξ' ρ
    have e := h _ (ρ.comp (SSA.EEC.Ren.wk (A := .sum a b)))
    rw [SSA.EEC.Ren.lift_comp, ← Cmp.ren_ren, ← Cmp.ren_ren] at e
    simp only [cmpSwitch, Indexed.EEC.carms, Cmp.ren, Cmp.wk₁_ren]
    exact .case_congr (.refl _) (.refl _) e
  · intro a b t Ξ' ρ
    simpa only [cmpSwitch, Indexed.EEC.carms, Cmp.ren, Cmp.wk₁_ren, Cmp.substTop_ren,
      Val.ren, SSA.EEC.Ren.lift] using cmp_arms U (t.ren ρ.lift)
  · intro a b y z w x h
    have e := h _ (SSA.EEC.Ren.id Ξ)
    rw [SSA.EEC.Ren.lift_id, Cmp.ren_id, Cmp.ren_id] at e
    exact .case_congr (.refl _) (.refl _) e

end Silmaril.Proofs.SSA.IndexedKrishnaswami.Elimination
