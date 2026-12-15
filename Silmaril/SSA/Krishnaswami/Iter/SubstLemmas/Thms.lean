module

public import Silmaril.SSA.Krishnaswami.Iter.SubstLemmas.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Iter.SubstLemmas

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Iter/SubstLemmas.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

namespace Tm

/-- Subsumption commutes with renaming. -/
theorem up_ren {ε : Eff} : {Γ Δ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) → (ρ : Ren Γ Δ) →
    (v.ren ρ).up (ε := ε) = v.up.ren ρ :=
  @proof_up_ren S ε

end Tm

@[simp]
theorem Subst.lift_id {Γ : Ctx S} {A : S.Ty} :
    (Subst.id Γ).lift (A := A) = Subst.id (A :: Γ) :=
  Subst.proof_lift_id

theorem Subst.lift_ofRen {Γ Δ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) :
    (Subst.ofRen ρ).lift (A := A) = Subst.ofRen ρ.lift :=
  Subst.proof_lift_ofRen ρ

theorem Subst.lift_renL {Γ Δ Θ : Ctx S} {A : S.Ty} (ρ : Ren Γ Δ) (σ : Subst Δ Θ) :
    (Subst.renL ρ σ).lift (A := A) = Subst.renL ρ.lift σ.lift :=
  Subst.proof_lift_renL ρ σ

theorem Subst.lift_renR {Γ Δ Θ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (ρ : Ren Δ Θ) :
    (Subst.renR σ ρ).lift (A := A) = Subst.renR σ.lift ρ.lift :=
  Subst.proof_lift_renR σ ρ

namespace Tm

theorem subst_ofRen {ε : Eff} {Γ Δ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) (ρ : Ren Γ Δ) :
    a.subst (Subst.ofRen ρ) = a.ren ρ :=
  proof_subst_ofRen a ρ

@[simp]
theorem subst_id {ε : Eff} {Γ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) : a.subst (Subst.id Γ) = a :=
  proof_subst_id a

theorem subst_ren {ε : Eff} {Γ Δ Θ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) (ρ : Ren Γ Δ)
    (σ : Subst Δ Θ) : (a.ren ρ).subst σ = a.subst (Subst.renL ρ σ) :=
  proof_subst_ren a ρ σ

theorem ren_subst {ε : Eff} {Γ Δ Θ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) (σ : Subst Γ Δ)
    (ρ : Ren Δ Θ) : (a.subst σ).ren ρ = a.subst (Subst.renR σ ρ) :=
  proof_ren_subst a σ ρ

/-- Subsumption commutes with substitution. -/
theorem up_subst {ε : Eff} : {Γ Δ : Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    (σ : Subst Γ Δ) → (v.subst σ).up (ε := ε) = v.up.subst σ :=
  @proof_up_subst S ε

end Tm

theorem Subst.lift_comp {Γ Δ Θ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (τ : Subst Δ Θ) :
    (σ.comp τ).lift (A := A) = σ.lift.comp τ.lift :=
  Subst.proof_lift_comp σ τ

namespace Tm

theorem subst_subst {ε : Eff} {Γ Δ Θ : Ctx S} {A : S.Ty} (a : Tm S ε Γ A) (σ : Subst Γ Δ)
    (τ : Subst Δ Θ) : (a.subst σ).subst τ = a.subst (σ.comp τ) :=
  proof_subst_subst a σ τ

/-! ## Single substitutions -/

/-- Weakening and then substituting for the new variable does nothing. -/
@[simp]
theorem subst₁_wk {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (a : Tm S ε Γ A) (v : Tm S .pure Γ B) :
    a.wk.subst₁ v = a :=
  proof_subst₁_wk a v

/-- Substitution commutes with a single substitution. -/
theorem subst_subst₁ {ε : Eff} {Γ Δ : Ctx S} {A B : S.Ty} (b : Tm S ε (A :: Γ) B)
    (v : Tm S .pure Γ A) (σ : Subst Γ Δ) :
    (b.subst₁ v).subst σ = (b.subst σ.lift).subst₁ (v.subst σ) :=
  proof_subst_subst₁ b v σ

/-- Renaming commutes with a single substitution. -/
theorem ren_subst₁ {ε : Eff} {Γ Δ : Ctx S} {A B : S.Ty} (b : Tm S ε (A :: Γ) B)
    (v : Tm S .pure Γ A) (ρ : Ren Γ Δ) :
    (b.subst₁ v).ren ρ = (b.ren ρ.lift).subst₁ (v.ren ρ) :=
  proof_ren_subst₁ b v ρ

end Tm

/-! ## Further identities (used by `SSA/Iter/Derived.lean`)

Commutation of the weakenings that occur in the rules of `Eqv` with lifted renamings and
substitutions, and descriptions of `substTop`, `subst₂` and `Subst.pair` by single
substitutions.  None of these is tagged `@[simp]`, so adding them changes no existing `simp`
call; pass them to `simp` explicitly. -/

theorem Subst.wk_eq_ofRen {Γ : Ctx S} {A : S.Ty} :
    (Subst.wk : Subst Γ (A :: Γ)) = Subst.ofRen Ren.wk := rfl

/-- Weakening commutes with a substitution and its lifting. -/
theorem Subst.renL_wk_lift {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) :
    Subst.renL Ren.wk (σ.lift (A := A)) = Subst.renR σ Ren.wk := rfl

theorem Subst.renL_wk_cons {Γ Δ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A) :
    Subst.renL Ren.wk (σ.cons v) = σ := rfl

theorem Subst.renL_id {Γ Δ : Ctx S} (σ : Subst Γ Δ) : Subst.renL (Ren.id Γ) σ = σ := rfl

theorem Subst.renL_comp {Γ Γ' Δ Θ : Ctx S} (ρ : Ren Γ Γ') (ρ' : Ren Γ' Δ) (σ : Subst Δ Θ) :
    Subst.renL (ρ.comp ρ') σ = Subst.renL ρ (Subst.renL ρ' σ) := rfl

theorem Subst.renR_comp {Γ Δ Θ Θ' : Ctx S} (σ : Subst Γ Δ) (ρ : Ren Δ Θ) (ρ' : Ren Θ Θ') :
    Subst.renR σ (ρ.comp ρ') = Subst.renR (Subst.renR σ ρ) ρ' := by
  funext B x; simp [Subst.renR, Tm.ren_ren]

theorem Subst.id_comp {Γ Δ : Ctx S} (σ : Subst Γ Δ) : (Subst.id Γ).comp σ = σ := by
  funext B x; simp [Subst.comp, Subst.id, Tm.subst]

theorem Subst.comp_id {Γ Δ : Ctx S} (σ : Subst Γ Δ) : σ.comp (Subst.id Δ) = σ := by
  funext B x; simp [Subst.comp]

/-- Substituting for the variable bound by a lifting. -/
theorem Subst.lift_comp_cons {Γ Δ Θ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (τ : Subst Δ Θ)
    (v : Tm S .pure Θ A) : σ.lift.comp (τ.cons v) = (σ.comp τ).cons v :=
  Subst.proof_lift_comp_cons σ τ v

/-- Composition after an extended substitution. -/
theorem Subst.cons_comp {Γ Δ Θ : Ctx S} {A : S.Ty} (σ : Subst Γ Δ) (v : Tm S .pure Δ A)
    (τ : Subst Δ Θ) : (σ.cons v).comp τ = (σ.comp τ).cons (v.subst τ) :=
  Subst.proof_cons_comp σ v τ

namespace Tm

/-! ### Weakening as a substitution -/

theorem subst_wk_eq {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (a : Tm S ε Γ A) :
    a.subst (Subst.wk (A := B)) = a.wk :=
  proof_subst_wk_eq a

theorem subst_wk_lift_eq {ε : Eff} {Γ : Ctx S} {A B C : S.Ty} (a : Tm S ε (B :: Γ) A) :
    a.subst (Subst.wk (A := C)).lift = a.wk₁ := by
  rw [Subst.wk_eq_ofRen, Subst.lift_ofRen, subst_ofRen]

/-! ### Subsumption and weakening -/

theorem up_wk {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (v : Tm S .pure Γ A) :
    (v.wk (B := B)).up (ε := ε) = v.up.wk := up_ren v _

theorem up_wk₁ {ε : Eff} {Γ : Ctx S} {A B C : S.Ty} (v : Tm S .pure (B :: Γ) A) :
    (v.wk₁ (C := C)).up (ε := ε) = v.up.wk₁ := up_ren v _

theorem up_subst₁ {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (w : Tm S .pure (A :: Γ) B)
    (v : Tm S .pure Γ A) : (w.subst₁ v).up (ε := ε) = w.up.subst₁ v := up_subst w _

theorem up_substTop {ε : Eff} {Γ : Ctx S} {A A' B : S.Ty} (w : Tm S .pure (A' :: Γ) B)
    (h : Tm S .pure (A :: Γ) A') : (w.substTop h).up (ε := ε) = w.up.substTop h := up_subst w _

/-! ### Weakenings and lifted renamings -/

theorem ren_wk {ε : Eff} {Γ Δ : Ctx S} {A B : S.Ty} (a : Tm S ε Γ A) (ρ : Ren Γ Δ) :
    (a.wk (B := B)).ren ρ.lift = (a.ren ρ).wk := by
  simp only [Tm.wk, ren_ren]; rfl

theorem ren_wk₁ {ε : Eff} {Γ Δ : Ctx S} {A B C : S.Ty} (a : Tm S ε (B :: Γ) A) (ρ : Ren Γ Δ) :
    (a.wk₁ (C := C)).ren ρ.lift.lift = (a.ren ρ.lift).wk₁ := by
  simp only [Tm.wk₁, ren_ren, ← Ren.lift_comp]; rfl

theorem ren_wk₁₂ {ε : Eff} {Γ Δ : Ctx S} {A B C D : S.Ty} (a : Tm S ε (B :: Γ) A)
    (ρ : Ren Γ Δ) :
    (a.wk₁₂ (C := C) (D := D)).ren ρ.lift.lift.lift = (a.ren ρ.lift).wk₁₂ := by
  simp only [Tm.wk₁₂, ren_ren, ← Ren.lift_comp]; rfl

theorem ren_wk_lift_lift {ε : Eff} {Γ Δ : Ctx S} {A B C D : S.Ty}
    (c : Tm S ε (B :: A :: Γ) C) (ρ : Ren Γ Δ) :
    (c.ren (Ren.wk (A := D)).lift.lift).ren ρ.lift.lift.lift
      = (c.ren ρ.lift.lift).ren Ren.wk.lift.lift := by
  simp only [ren_ren, ← Ren.lift_comp]; rfl

theorem wk₁_wk₁ {ε : Eff} {Γ : Ctx S} {A B C D : S.Ty} (a : Tm S ε (B :: Γ) A) :
    (a.wk₁ (C := D)).wk₁ (C := C) = a.wk₁₂ := by
  simp only [Tm.wk₁, Tm.wk₁₂, ren_ren, ← Ren.lift_comp]

theorem wk₁_ren_wk_lift_lift {ε : Eff} {Γ : Ctx S} {A B C D : S.Ty} (a : Tm S ε (B :: Γ) A) :
    (a.wk₁ (C := C)).ren (Ren.wk (A := D)).lift.lift = a.wk₁₂ := by
  simp only [Tm.wk₁, Tm.wk₁₂, ren_ren, ← Ren.lift_comp]; rfl

/-! ### Weakenings and lifted substitutions -/

theorem subst_wk {ε : Eff} {Γ Δ : Ctx S} {A B : S.Ty} (a : Tm S ε Γ A) (σ : Subst Γ Δ) :
    (a.wk (B := B)).subst σ.lift = (a.subst σ).wk := by
  simp only [Tm.wk, subst_ren, ren_subst, Subst.renL_wk_lift]

theorem subst_wk₁ {ε : Eff} {Γ Δ : Ctx S} {A B C : S.Ty} (a : Tm S ε (B :: Γ) A)
    (σ : Subst Γ Δ) : (a.wk₁ (C := C)).subst σ.lift.lift = (a.subst σ.lift).wk₁ := by
  simp only [Tm.wk₁, subst_ren, ren_subst, ← Subst.lift_renL, ← Subst.lift_renR,
    Subst.renL_wk_lift]

theorem subst_wk₁₂ {ε : Eff} {Γ Δ : Ctx S} {A B C D : S.Ty} (a : Tm S ε (B :: Γ) A)
    (σ : Subst Γ Δ) :
    (a.wk₁₂ (C := C) (D := D)).subst σ.lift.lift.lift = (a.subst σ.lift).wk₁₂ := by
  rw [← wk₁_wk₁, ← wk₁_wk₁, subst_wk₁, subst_wk₁]

theorem subst_wk_lift_lift {ε : Eff} {Γ Δ : Ctx S} {A B C D : S.Ty}
    (c : Tm S ε (B :: A :: Γ) C) (σ : Subst Γ Δ) :
    (c.ren (Ren.wk (A := D)).lift.lift).subst σ.lift.lift.lift
      = (c.subst σ.lift.lift).ren Ren.wk.lift.lift := by
  simp only [subst_ren, ren_subst, ← Subst.lift_renL, ← Subst.lift_renR, Subst.renL_wk_lift]

/-- Weakening and then substituting with an extended substitution forgets the extension. -/
theorem wk_subst_cons {ε : Eff} {Γ Δ : Ctx S} {A B : S.Ty} (a : Tm S ε Γ A) (σ : Subst Γ Δ)
    (v : Tm S .pure Δ B) : a.wk.subst (σ.cons v) = a.subst σ := by
  simp only [Tm.wk, subst_ren, Subst.renL_wk_cons]

/-- The same, under one binder. -/
theorem wk₁_subst_cons_lift {ε : Eff} {Γ Δ : Ctx S} {A B C : S.Ty} (a : Tm S ε (C :: Γ) A)
    (σ : Subst Γ Δ) (v : Tm S .pure Δ B) : a.wk₁.subst (σ.cons v).lift = a.subst σ.lift := by
  simp only [Tm.wk₁, subst_ren, ← Subst.lift_renL, Subst.renL_wk_cons]

/-! ### Single substitutions, `substTop`, `subst₂` and `Subst.pair` -/

/-- A lifted substitution followed by a single substitution is an extended substitution. -/
theorem subst_lift_subst₁ {ε : Eff} {Γ Δ : Ctx S} {A B : S.Ty} (b : Tm S ε (A :: Γ) B)
    (σ : Subst Γ Δ) (v : Tm S .pure Δ A) : (b.subst σ.lift).subst₁ v = b.subst (σ.cons v) := by
  simp only [Tm.subst₁, subst_subst, Subst.lift_comp_cons, Subst.comp_id]

/-- `[h/x']b` is a single substitution into the weakening of `b` under its binder. -/
theorem substTop_eq {ε : Eff} {Γ : Ctx S} {A A' B : S.Ty} (b : Tm S ε (A' :: Γ) B)
    (h : Tm S .pure (A :: Γ) A') : b.substTop h = b.wk₁.subst₁ h := by
  simp only [Tm.substTop, Tm.subst₁, Tm.wk₁, subst_ren]
  congr 1; funext C x; cases x <;> rfl

/-- `[x/x']b` is `b`. -/
theorem substTop_var {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (b : Tm S ε (A :: Γ) B) :
    b.substTop (.var .z) = b := by
  have : (Subst.wk.cons (.var .z) : Subst (A :: Γ) (A :: Γ)) = Subst.id _ := by
    funext C x; cases x <;> rfl
  simp only [Tm.substTop, this, subst_id]

/-- `[x/x'](b weakened under x')` is `b`. -/
theorem wk₁_subst₁_var {ε : Eff} {Γ : Ctx S} {A B : S.Ty} (b : Tm S ε (A :: Γ) B) :
    b.wk₁.subst₁ (.var .z) = b := by
  rw [← substTop_eq, substTop_var]

/-- Renaming commutes with `substTop`. -/
theorem ren_substTop {ε : Eff} {Γ Δ : Ctx S} {A A' B : S.Ty} (b : Tm S ε (A' :: Γ) B)
    (h : Tm S .pure (A :: Γ) A') (ρ : Ren Γ Δ) :
    (b.substTop h).ren ρ.lift = (b.ren ρ.lift).substTop (h.ren ρ.lift) := by
  simp only [Tm.substTop, ren_subst, subst_ren]
  congr 1; funext C x; cases x <;> rfl

/-- Substitution commutes with `substTop`. -/
theorem subst_substTop {ε : Eff} {Γ Δ : Ctx S} {A A' B : S.Ty} (b : Tm S ε (A' :: Γ) B)
    (h : Tm S .pure (A :: Γ) A') (σ : Subst Γ Δ) :
    (b.substTop h).subst σ.lift = (b.subst σ.lift).substTop (h.subst σ.lift) :=
  proof_subst_substTop b h σ

/-- `[v/x][h/x']b = [[v/x]h/x']b`. -/
theorem substTop_subst₁ {ε : Eff} {Γ : Ctx S} {A A' B : S.Ty} (b : Tm S ε (A' :: Γ) B)
    (h : Tm S .pure (A :: Γ) A') (v : Tm S .pure Γ A) :
    (b.substTop h).subst₁ v = b.subst₁ (h.subst₁ v) :=
  proof_substTop_subst₁ b h v

/-- `substTop` of a term weakened under its binder: the substitution reaches nothing. -/
theorem wk₁_subst_wk_cons_lift {ε : Eff} {Γ : Ctx S} {A A' B C : S.Ty}
    (b : Tm S ε (C :: Γ) B) (h : Tm S .pure (A :: Γ) A') :
    b.wk₁.subst (Subst.wk.cons h).lift = b.wk₁ := by
  rw [wk₁_subst_cons_lift, subst_wk_lift_eq]

/-- `[v/x, w/y]e` as two single substitutions, the outer variable first. -/
theorem subst₂_eq {ε : Eff} {Γ : Ctx S} {A B C : S.Ty} (e : Tm S ε (B :: A :: Γ) C)
    (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    e.subst₂ v w = (e.subst ((Subst.id Γ).cons v).lift).subst₁ w :=
  (subst_lift_subst₁ e _ w).symm

/-- `[v/x, w/y]e` as two single substitutions, the inner variable first. -/
theorem subst₂_eq' {ε : Eff} {Γ : Ctx S} {A B C : S.Ty} (e : Tm S ε (B :: A :: Γ) C)
    (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    e.subst₂ v w = (e.subst₁ w.wk).subst₁ v := by
  simp only [Tm.subst₂, Tm.subst₁, subst_subst, Subst.cons_comp, Subst.id_comp, wk_subst_cons,
    subst_id]

/-- `[(x, y)/w]e` is a single substitution into the weakening of `e` under its binder. -/
theorem subst_pair_eq {ε : Eff} {Γ : Ctx S} {A B C : S.Ty} (e : Tm S ε (.prod A B :: Γ) C) :
    e.subst Subst.pair = e.wk₁₂.subst₁ (.pair (.var (.s .z)) (.var .z)) := by
  simp only [Tm.subst₁, Tm.wk₁₂, subst_ren]
  congr 1; funext D x; cases x <;> rfl

/-- `[v/x, w/y][(x, y)/z]e = [(v, w)/z]e`. -/
theorem subst_pair_subst₂ {ε : Eff} {Γ : Ctx S} {A B C : S.Ty}
    (e : Tm S ε (.prod A B :: Γ) C) (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) :
    (e.subst Subst.pair).subst₂ v w = e.subst₁ (.pair v w) := by
  simp only [Tm.subst₂, Tm.subst₁, subst_subst]
  congr 1; funext D x
  cases x <;> simp [Subst.comp, Subst.pair, Subst.wk₂, Subst.cons, Subst.id, Tm.subst]

/-! ### A `let` whose body is weakened under its binder

The shape `let y' = e; t` with `t` not mentioning the variables of `e` other than `y'`
(proofs.md §6.4 writes it `T(e)`). -/

theorem wk₁_wk₁₂ {ε : Eff} {Γ : Ctx S} {A B C D E : S.Ty} (a : Tm S ε (B :: Γ) A) :
    (a.wk₁ (C := E)).wk₁₂ (C := C) (D := D)
      = a.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift := by
  simp only [Tm.wk₁, Tm.wk₁₂, ren_ren, ← Ren.lift_comp]; rfl

theorem wk₁_let_wk₁ {ε : Eff} {Γ : Ctx S} {A B C D : S.Ty} (e : Tm S ε (A :: Γ) B)
    (t : Tm S ε (B :: Γ) C) : (Tm.let_ e t.wk₁).wk₁ (C := D) = .let_ e.wk₁ t.wk₁₂ := by
  simp only [Tm.wk₁, Tm.ren]
  rw [wk₁_ren_wk_lift_lift]

theorem substTop_let_wk₁ {ε : Eff} {Γ : Ctx S} {A A' B C : S.Ty} (e : Tm S ε (A' :: Γ) B)
    (t : Tm S ε (B :: Γ) C) (h : Tm S .pure (A :: Γ) A') :
    (Tm.let_ e t.wk₁).substTop h = .let_ (e.substTop h) t.wk₁ := by
  simp only [Tm.substTop, Tm.subst, wk₁_subst_wk_cons_lift]

theorem subst₁_let_wk₁ {ε : Eff} {Γ : Ctx S} {A B C : S.Ty} (e : Tm S ε (A :: Γ) B)
    (t : Tm S ε (B :: Γ) C) (v : Tm S .pure Γ A) :
    (Tm.let_ e t.wk₁).subst₁ v = .let_ (e.subst₁ v) t := by
  simp only [Tm.subst₁, Tm.subst, wk₁_subst_cons_lift, Subst.lift_id, subst_id]

/-- Weakening past two variables under a binder, then identifying the second with the third. -/
theorem wk₁_wk₁₂_subst_lift_lift {ε : Eff} {Γ : Ctx S} {A B C E : S.Ty}
    (b : Tm S ε (B :: Γ) A) :
    ((b.wk₁ (C := C)).wk₁₂ (C := E) (D := C)).subst
        ((Subst.id (C :: Γ)).cons (.var .z)).lift.lift
      = b.wk₁₂ := by
  rw [← wk₁_wk₁, ← wk₁_wk₁, subst_wk₁, wk₁_subst_cons_lift, Subst.lift_id, subst_id]

end Tm

/-! The applied renamings shared by `Trans/CSubst.lean` and `Complete/Inst.lean`. -/

namespace Ren

variable {Γ Δ Θ : Ctx S} {A B : S.Ty}

theorem comp_apply (ρ : Ren Γ Δ) (ρ' : Ren Δ Θ) (x : Var Γ A) :
    (ρ.comp ρ') x = ρ' (ρ x) := rfl

theorem wk_apply (x : Var Γ A) : (Ren.wk (A := B)) x = .s x := rfl

theorem id_apply (x : Var Γ A) : Ren.id Γ x = x := rfl

end Ren

end SSA
