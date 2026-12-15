module

public import Silmaril.SSA.Krishnaswami.Iter.SubstLemmas.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Iter/SubstLemmas.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

namespace Tm

theorem proof_up_ren {ε : Eff} : {Γ Δ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) → (ρ : Ren Γ Δ) →
    (v.ren ρ).up (ε := ε) = v.up.ren ρ
  | _, _, _, .var x, ρ => by simp [Tm.up, Tm.ren]
  | _, _, _, .pop p a, ρ => by simp [Tm.up, Tm.ren, proof_up_ren a]
  | _, _, _, .let_ a b, ρ => by simp [Tm.up, Tm.ren, proof_up_ren a, proof_up_ren b]
  | _, _, _, .unit, ρ => by simp [Tm.up, Tm.ren]
  | _, _, _, .pair a b, ρ => by simp [Tm.up, Tm.ren, proof_up_ren a, proof_up_ren b]
  | _, _, _, .letpair a c, ρ => by simp [Tm.up, Tm.ren, proof_up_ren a, proof_up_ren c]
  | _, _, _, .inl a, ρ => by simp [Tm.up, Tm.ren, proof_up_ren a]
  | _, _, _, .inr a, ρ => by simp [Tm.up, Tm.ren, proof_up_ren a]
  | _, _, _, .case a b c, ρ => by simp [Tm.up, Tm.ren, proof_up_ren a, proof_up_ren b, proof_up_ren c]
  | _, _, _, .abort a, ρ => by simp [Tm.up, Tm.ren, proof_up_ren a]

end Tm

@[local simp]
theorem Subst.proof_lift_id {Γ : Ctx S} {A : S.Ty} :
    (Subst.id Γ).lift (A := A) = Subst.id (A :: Γ) := by
  funext B x; cases x <;> rfl

theorem Subst.proof_lift_ofRen {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) :
    (Subst.ofRen ρ).lift (A := A) = Subst.ofRen ρ.lift := by
  funext B x; cases x <;> rfl

theorem Subst.proof_lift_renL {Γ Δ Θ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (σ : Subst Δ Θ) :
    (Subst.renL ρ σ).lift (A := A) = Subst.renL ρ.lift σ.lift := by
  funext B x; cases x <;> rfl

theorem Subst.proof_lift_renR {Γ Δ Θ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (ρ : Ren Δ Θ) :
    (Subst.renR σ ρ).lift (A := A) = Subst.renR σ.lift ρ.lift := by
  funext B x
  cases x with
  | z => rfl
  | s x => simp [Subst.lift, Subst.renR, Tm.ren_ren, Ren.wk_comp_lift]

namespace Tm

theorem proof_subst_ofRen {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) (ρ : Ren Γ Δ) :
    a.subst (Subst.ofRen ρ) = a.ren ρ := by
  induction a generalizing Δ <;> simp_all [Tm.subst, Tm.ren, Subst.proof_lift_ofRen]
  simp [Subst.ofRen, Tm.up]

@[local simp]
theorem proof_subst_id {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) : a.subst (Subst.id Γ) = a := by
  induction a <;> simp_all [Tm.subst]
  simp [Subst.id, Tm.up]

theorem proof_subst_ren {ε : Eff} {Γ Δ Θ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) (ρ : Ren Γ Δ)
    (σ : Subst Δ Θ) : (a.ren ρ).subst σ = a.subst (Subst.renL ρ σ) := by
  induction a generalizing Δ Θ <;> simp_all [Tm.subst, Tm.ren, Subst.proof_lift_renL]
  simp [Subst.renL]

theorem proof_ren_subst {ε : Eff} {Γ Δ Θ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) (σ : Subst Γ Δ)
    (ρ : Ren Δ Θ) : (a.subst σ).ren ρ = a.subst (Subst.renR σ ρ) := by
  induction a generalizing Δ Θ <;> simp_all [Tm.subst, Tm.ren, Subst.proof_lift_renR]
  simp [Subst.renR, proof_up_ren]

theorem proof_up_subst {ε : Eff} : {Γ Δ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (σ : Subst Γ Δ) → (v.subst σ).up (ε := ε) = v.up.subst σ
  | _, _, _, .var x, σ => by simp [Tm.up, Tm.subst]
  | _, _, _, .pop p a, σ => by simp [Tm.up, Tm.subst, proof_up_subst a]
  | _, _, _, .let_ a b, σ => by simp [Tm.up, Tm.subst, proof_up_subst a, proof_up_subst b]
  | _, _, _, .unit, σ => by simp [Tm.up, Tm.subst]
  | _, _, _, .pair a b, σ => by simp [Tm.up, Tm.subst, proof_up_subst a, proof_up_subst b]
  | _, _, _, .letpair a c, σ => by simp [Tm.up, Tm.subst, proof_up_subst a, proof_up_subst c]
  | _, _, _, .inl a, σ => by simp [Tm.up, Tm.subst, proof_up_subst a]
  | _, _, _, .inr a, σ => by simp [Tm.up, Tm.subst, proof_up_subst a]
  | _, _, _, .case a b c, σ => by simp [Tm.up, Tm.subst, proof_up_subst a, proof_up_subst b, proof_up_subst c]
  | _, _, _, .abort a, σ => by simp [Tm.up, Tm.subst, proof_up_subst a]

end Tm

theorem Subst.proof_lift_comp {Γ Δ Θ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (σ.comp τ).lift (A := A) = σ.lift.comp τ.lift := by
  funext B x
  cases x with
  | z => simp [Subst.lift, Subst.comp, Tm.subst]
  | s x =>
    simp only [Subst.lift, Subst.comp, Tm.wk, Tm.proof_ren_subst, Tm.proof_subst_ren]
    rfl

namespace Tm

theorem proof_subst_subst {ε : Eff} {Γ Δ Θ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) (σ : Subst Γ Δ)
    (τ : Subst Δ Θ) : (a.subst σ).subst τ = a.subst (σ.comp τ) := by
  induction a generalizing Δ Θ <;> simp_all [Tm.subst, Subst.proof_lift_comp]
  simp [Subst.comp, proof_up_subst]

@[local simp]
theorem proof_subst₁_wk {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (a : Tm S ε Γ A) (v : Tm S .pure Γ B) :
    a.wk.subst₁ v = a := by
  simp only [Tm.wk, Tm.subst₁, proof_subst_ren]
  exact proof_subst_id a

theorem proof_subst_subst₁ {ε : Eff} {Γ Δ : Ctx S} {A B : S.Ty} (b : Tm S ε (A :: Γ) B)
    (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (b.subst₁ v).subst σ = (b.subst σ.lift).subst₁ (v.subst σ) := by
  simp only [Tm.subst₁, proof_subst_subst]
  congr 1
  funext C x
  cases x with
  | z => simp [Subst.comp, Subst.cons, Subst.lift, Tm.subst]
  | s x =>
    simp only [Subst.comp, Subst.cons, Subst.lift, Subst.id, Tm.subst, up_pure, Tm.wk, proof_subst_ren]
    exact (proof_subst_id _).symm

theorem proof_ren_subst₁ {ε : Eff} {Γ Δ : Ctx S} {A B : S.Ty} (b : Tm S ε (A :: Γ) B)
    (v : Tm S .pure Γ A) (ρ : Ren Γ Δ) :
    (b.subst₁ v).ren ρ = (b.ren ρ.lift).subst₁ (v.ren ρ) := by
  simp only [Tm.subst₁, proof_ren_subst, proof_subst_ren]
  congr 1
  funext C x
  cases x <;> rfl

end Tm

theorem Subst.proof_lift_comp_cons {Γ Δ Θ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (τ : Subst Δ Θ)
    (v : Tm S .pure Θ A) : σ.lift.comp (τ.cons v) = (σ.comp τ).cons v := by
  funext B x
  cases x with
  | z => simp [Subst.comp, Subst.lift, Subst.cons, Tm.subst]
  | s x => simp only [Subst.comp, Subst.lift, Subst.cons, Tm.wk, Tm.proof_subst_ren]; rfl

theorem Subst.proof_cons_comp {Γ Δ Θ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A)
    (τ : Subst Δ Θ) : (σ.cons v).comp τ = (σ.comp τ).cons (v.subst τ) := by
  funext B x; cases x <;> rfl

namespace Tm

theorem proof_subst_wk_eq {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (a : Tm S ε Γ A) :
    a.subst (Subst.wk (A := B)) = a.wk :=
  proof_subst_ofRen a Ren.wk

theorem proof_subst_substTop {ε : Eff} {Γ Δ : Ctx S} {A A' B : S.Ty} (b : Tm S ε (A' :: Γ) B)
    (h : Tm S .pure (A :: Γ) A') (σ : Subst Γ Δ) :
    (b.substTop h).subst σ.lift = (b.subst σ.lift).substTop (h.subst σ.lift) := by
  simp only [Tm.substTop, proof_subst_subst, Subst.proof_lift_comp_cons, Subst.proof_cons_comp]
  congr 2
  funext C x
  simp only [Subst.comp, Subst.wk, Subst.lift, Tm.subst, up_pure, proof_subst_wk_eq]

theorem proof_substTop_subst₁ {ε : Eff} {Γ : Ctx S} {A A' B : S.Ty} (b : Tm S ε (A' :: Γ) B)
    (h : Tm S .pure (A :: Γ) A') (v : Tm S .pure Γ A) :
    (b.substTop h).subst₁ v = b.subst₁ (h.subst₁ v) := by
  simp only [Tm.substTop, Tm.subst₁, proof_subst_subst, Subst.proof_cons_comp]
  congr 2
  funext C x
  simp [Subst.comp, Subst.wk, Subst.cons, Subst.id, Tm.subst]

end Tm

end SSA
