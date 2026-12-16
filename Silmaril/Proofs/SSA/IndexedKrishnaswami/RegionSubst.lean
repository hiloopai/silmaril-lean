module

public import Silmaril.SSA.IndexedKrishnaswami.RegionSubst
public import Silmaril.Proofs.SSA.IndexedKrishnaswami.Map

public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami

open _root_.SSA SSA.Indexed

variable {S : Sig} {d : Dialect} {Γ Ξ Θ L : Ctx S}

theorem subst_ren (t : Rgn S Γ L) (ρ : Ren Γ Ξ) (σ : Subst Ξ Θ) :
    (t.ren ρ).subst σ = t.subst (Subst.renL ρ σ) := by
  induction t generalizing Ξ Θ <;>
    simp only [Rgn.ren, Rgn.subst, Tm.subst_ren, Subst.lift_renL, *]

theorem ren_subst (t : Rgn S Γ L) (σ : Subst Γ Ξ) (ρ : Ren Ξ Θ) :
    (t.subst σ).ren ρ = t.subst (Subst.renR σ ρ) := by
  induction t generalizing Ξ Θ <;>
    simp only [Rgn.ren, Rgn.subst, Tm.ren_subst, Subst.lift_renR, *]

theorem arms_subst (σ : Subst Γ Ξ) {a b : S.Ty} (l : Rgn S (a :: Γ) L) (r : Rgn S (b :: Γ) L) :
    (Lex.arms l r).subst σ.lift = Lex.arms (l.subst σ.lift) (r.subst σ.lift) := by
  simp only [Lex.arms, Rgn.subst, Tm.subst, Subst.lift, Tm.up_pure, subst_ren, ren_subst,
    ← Subst.lift_renL, ← Subst.lift_renR, Subst.renL_wk_lift]

theorem cases_subst {ε : Eff} {n : Nat} (σ : Subst Γ Ξ) (A : Fin n → S.Ty)
    (v : Tm S ε Γ (sum.fold A)) (k : ∀ i, Rgn S (A i :: Γ) L) :
    (Lex.cases A v k).subst σ = Lex.cases A (v.subst σ) (fun i => (k i).subst σ.lift) := by
  unfold Lex.cases
  exact switch_map (P := Tm S ε Γ) (P' := Tm S ε Ξ)
    (Q := fun a => Rgn S (a :: Γ) L) (Q' := fun a => Rgn S (a :: Ξ) L)
    (R := Rgn S Γ L) (R' := Rgn S Ξ L)
    (fun t => t.subst σ) (fun r => r.subst σ.lift) (fun r => r.subst σ)
    (fun _ => by simp [Rgn.subst, Rgn.abort, Tm.subst, Subst.lift])
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    (by simp [Rgn.subst, Rgn.abort, Tm.subst, Subst.lift]) (arms_subst σ) A v k

theorem expand_subst_region (σ : Subst Γ Ξ) (r : Region d S Γ L) :
    (r.subst σ).expand = r.expand.subst σ := by
  induction r generalizing Ξ <;>
    simp only [Region.subst, Region.expand, Rgn.subst, Expr.expand_subst, cases_subst, *]

end Silmaril.Proofs.SSA.IndexedKrishnaswami
