module

public import Silmaril.SSA.IndexedKrishnaswami.Stoup
import Silmaril.Proofs.SSA.IndexedKrishnaswami.Map

public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami

open _root_.SSA SSA.Indexed

variable {S : Sig} {d : Dialect} {n : Nat}

section Labels

variable {Γ : Ctx S} {L M : S.LTy} (t : Lbl S Γ L M)

private theorem tuple_ssubst (A : Fin n → S.LTy) (xs : ∀ i, Lbl S Γ M (A i)) :
    (Lab.tuple A xs).ssubst t = Lab.tuple A (fun i => (xs i).ssubst t) :=
  pack_map (P := Lbl S Γ M) (Q := Lbl S Γ L) (fun u => u.ssubst t)
    (by simp [LTm.ssubst]) (fun _ _ => by simp [LTm.ssubst]) A xs

private theorem get_ssubst (A : Fin n → S.LTy) (i : Fin n) (x : Lbl S Γ M (labels.fold A)) :
    (Lab.get A i x).ssubst t = Lab.get A i (x.ssubst t) :=
  pick_map (P := Lbl S Γ M) (Q := Lbl S Γ L) (fun u => u.ssubst t)
    (fun _ => by simp [LTm.ssubst]) (fun _ => by simp [LTm.ssubst]) A i x

private theorem cases_ssubst (A : Fin n → S.Ty) (v : Tm S .pure Γ (sum.fold A))
    (k : ∀ i, Reg S (A i :: Γ) M) :
    (Lab.cases A v k).ssubst t = Lab.cases A v (fun i => (k i).ssubst t.wk) := by
  unfold Lab.cases
  exact switch_map (P := Tm S .pure Γ) (P' := Tm S .pure Γ)
    (Q := fun a => Reg S (a :: Γ) M) (Q' := fun a => Reg S (a :: Γ) L)
    (R := Reg S Γ M) (R' := Reg S Γ L) id (fun r => r.ssubst t.wk) (fun r => r.ssubst t)
    (fun _ => by simp [LTm.ssubst]) (fun _ _ => by simp [LTm.ssubst])
    (fun _ _ _ => by simp [LTm.ssubst]) (by simp [LTm.ssubst])
    (fun _ _ => by simp [Lab.arms, LTm.ssubst, LTm.ssubst_wk_wk₁]) A v k

end Labels

theorem expand_ssubst_control {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} :
    (u : Control d S Γ M P) → (t : Control d S Γ L (.lab M)) →
      (u.ssubst t).expand = u.expand.ssubst t.expand
  | .stoup, t => by
      simp only [Control.ssubst, Control.expand, LTm.ssubst]
  | .lam r, t => by
      simp only [Control.ssubst, Control.expand, LTm.ssubst,
        expand_ssubst_control r t.wk, Control.expand_wk]
  | .fix s u, t => by
      simp only [Control.ssubst, Control.expand, LTm.ssubst,
        expand_ssubst_control s t]
  | .app s v, t => by
      simp only [Control.ssubst, Control.expand, LTm.ssubst,
        expand_ssubst_control s t]
  | .let_ v r, t => by
      simp only [Control.ssubst, Control.expand, LTm.ssubst,
        expand_ssubst_control r t.wk, Control.expand_wk]
  | .op f v r, t => by
      simp only [Control.ssubst, Control.expand, LTm.ssubst,
        expand_ssubst_control r t.wk, Control.expand_wk]
  | .letpair v r, t => by
      simp only [Control.ssubst, Control.expand, LTm.ssubst,
        expand_ssubst_control r t.wk.wk, Control.expand_wk]
  | .slet s u, t => by
      simp only [Control.ssubst, Control.expand, LTm.ssubst,
        expand_ssubst_control s t]
  | .tuple f A xs, t => by
      simp only [Control.ssubst, Control.expand, tuple_ssubst]
      exact congrArg _ (funext fun i => expand_ssubst_control (xs i) t)
  | .get f A i u, t => by
      simp only [Control.ssubst, Control.expand, get_ssubst,
        expand_ssubst_control u t]
  | .cases f A v k, t => by
      simp only [Control.ssubst, Control.expand, cases_ssubst]
      apply congrArg _ (funext fun i => ?_)
      simpa only [Control.expand_wk] using expand_ssubst_control (k i) t.wk

open SSA.EEC (Cmp Val VTy Stoup)
open SSA.Indexed.EEC (withs oplus record proj inject ccases matchSum)

section Computations

variable {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P Q : SSA.EEC.CTy S.Base} (t : Cmp S Γ Δ P)

private theorem record_ssubst (A : Fin n → SSA.EEC.CTy S.Base) (xs : ∀ i, Cmp S Γ (some P) (A i)) :
    (record A xs).ssubst t = record A (fun i => (xs i).ssubst t) :=
  pack_map (P := Cmp S Γ (some P)) (Q := Cmp S Γ Δ) (fun u => u.ssubst t)
    (by simp [Cmp.ssubst]) (fun _ _ => by simp [Cmp.ssubst]) A xs

private theorem proj_ssubst (A : Fin n → SSA.EEC.CTy S.Base) (i : Fin n)
    (x : Cmp S Γ (some P) (withs.fold A)) : (proj A i x).ssubst t = proj A i (x.ssubst t) :=
  pick_map (P := Cmp S Γ (some P)) (Q := Cmp S Γ Δ) (fun u => u.ssubst t)
    (fun _ => by simp [Cmp.ssubst]) (fun _ => by simp [Cmp.ssubst]) A i x

private theorem inject_ssubst (A : Fin n → SSA.EEC.CTy S.Base) (i : Fin n)
    (x : Cmp S Γ (some P) (A i)) : (inject A i x).ssubst t = inject A i (x.ssubst t) :=
  tag_map (P := Cmp S Γ (some P)) (Q := Cmp S Γ Δ) (fun u => u.ssubst t)
    (fun _ => by simp [Cmp.ssubst]) (fun _ => by simp [Cmp.ssubst]) A i x

private theorem ccases_ssubst (A : Fin n → VTy S.Base) (v : Val S Γ (Indexed.EEC.sum.fold A))
    (k : ∀ i, Cmp S (A i :: Γ) (some P) Q) :
    (ccases A v k).ssubst t = ccases A v (fun i => (k i).ssubst t.wk) := by
  unfold ccases
  exact switch_map (P := Val S Γ) (P' := Val S Γ)
    (Q := fun a => Cmp S (a :: Γ) (some P) Q) (Q' := fun a => Cmp S (a :: Γ) Δ Q)
    (R := Cmp S Γ (some P) Q) (R' := Cmp S Γ Δ Q)
    id (fun u => u.ssubst t.wk) (fun u => u.ssubst t)
    (fun _ => by simp [Cmp.ssubst]) (fun _ _ => by simp [Cmp.ssubst])
    (fun _ _ _ => by simp [Cmp.ssubst]) (by simp [Cmp.ssubst])
    (fun _ _ => by simp only [Indexed.EEC.carms, Cmp.ssubst, Cmp.wk₁, Cmp.ssubst_ren,
      Cmp.wk_ren_lift]) A v k

private theorem matchSum_ssubst (A : Fin n → SSA.EEC.CTy S.Base)
    (v : Cmp S Γ (some P) (oplus.fold A)) (k : ∀ i, Cmp S Γ (some (A i)) Q) :
    (matchSum A v k).ssubst t = matchSum A (v.ssubst t) k := by
  unfold matchSum
  exact switch_map (P := Cmp S Γ (some P)) (P' := Cmp S Γ Δ)
    (Q := fun a => Cmp S Γ (some a) Q) (Q' := fun a => Cmp S Γ (some a) Q)
    (R := Cmp S Γ (some P) Q) (R' := Cmp S Γ Δ Q)
    (fun u => u.ssubst t) id (fun u => u.ssubst t)
    (fun _ => by simp [Cmp.ssubst]) (fun _ _ => by simp [Cmp.ssubst])
    (fun _ _ _ => by simp [Cmp.ssubst]) rfl (fun _ _ => rfl) A v k

end Computations

theorem expand_ssubst_comp {Γ : SSA.EEC.Ctx S} {Δ : Stoup S} {P Q : SSA.EEC.CTy S.Base} :
    {D : Stoup S} → (u : Comp d S Γ D Q) → (h : D = some P) → (t : Comp d S Γ Δ P) →
      (u.ssubstOf h t).expand = (h ▸ u.expand : Cmp S Γ (some P) Q).ssubst t.expand
  | _, .let_ v u, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, Cmp.ssubst,
        expand_ssubst_comp u rfl t.wk, Comp.expand_wk]
  | _, .letpair v u, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, Cmp.ssubst,
        expand_ssubst_comp u rfl t.wk.wk, Comp.expand_wk, Cmp.wk, Cmp.ren_ren]
  | _, .stoup, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, Cmp.ssubst]
  | _, .lapp v u, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, Cmp.ssubst,
        expand_ssubst_comp u rfl t]
  | _, .slet u k, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, Cmp.ssubst,
        expand_ssubst_comp u rfl t]
  | _, .letstar u k, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, Cmp.ssubst,
        expand_ssubst_comp u rfl t]
  | _, .tens v u, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, Cmp.ssubst,
        expand_ssubst_comp u rfl t]
  | _, .lettens u k, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, Cmp.ssubst,
        expand_ssubst_comp u rfl t]
  | _, .lam u, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, Cmp.ssubst,
        expand_ssubst_comp u rfl t.wk, Comp.expand_wk]
  | _, .app u v, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, Cmp.ssubst,
        expand_ssubst_comp u rfl t]
  | _, .opl f v u, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, Cmp.ssubst,
        expand_ssubst_comp u rfl t]
  | _, .iter s b, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, Cmp.ssubst,
        expand_ssubst_comp s rfl t]
  | _, .fix s b, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, Cmp.ssubst,
        expand_ssubst_comp s rfl t]
  | _, .tuple f A xs, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, record_ssubst]
      exact congrArg _ (funext fun i => expand_ssubst_comp (xs i) rfl t)
  | _, .get f A i u, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, proj_ssubst,
        expand_ssubst_comp u rfl t]
  | _, .tag f A i u, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, inject_ssubst,
        expand_ssubst_comp u rfl t]
  | _, .cases f A v k, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, ccases_ssubst]
      apply congrArg _ (funext fun i => ?_)
      simpa only [Comp.expand_wk] using expand_ssubst_comp (k i) rfl t.wk
  | _, .matchSum f A u k, rfl, t => by
      simp only [Comp.ssubstOf, Comp.expand, matchSum_ssubst,
        expand_ssubst_comp u rfl t]

end Silmaril.Proofs.SSA.IndexedKrishnaswami
