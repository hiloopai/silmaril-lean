module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Whisker

/-! # Proofs: pure one-variable terms are central

A pure term commutes with an arbitrary arrow on the other tensor component.
Both schedules normalize to `let₂ p (let₁ (g on its slot) (pair (t on its slot) x₀))`
or its mirror. The only step that moves a computation past another is pure
`letBeta` on `t`, which substitutes a pure term; two arbitrary effects are
never exchanged.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.PremonoidalProofs

open Silmaril.Isotope.LetCase.LocallyNameless (HasType Tm Pure)

local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-! ## Term identities -/

theorem bsubst_rename_const {n m : Nat} (σ : Fin n → Tm Empty Φ m) (k : Fin n) (j : Fin m)
    (h : σ k = .bv j) (t : Tm Empty Φ 1) :
    Tm.bsubst σ (Tm.rename (fun _ => k) t) = Tm.rename (fun _ => j) t := by
  rw [Tm.bsubst_rename, ← Tm.bsubst_bv_eq_rename]
  exact Tm.bsubst_congr (fun _ => h) t

theorem lift_rename_const {n : Nat} (k : Fin n) (t : Tm Empty Φ 1) :
    Tm.lift (Tm.rename (fun _ => k) t) = Tm.rename (fun _ => k.succ) t := by
  rw [Tm.lift, Tm.rename_comp]

theorem instantiate_left_schedule (g t : Tm Empty Φ 1) :
    Tm.instantiate (.let₁ (onSecond (n := 2) g) (.pair (.bv 1) (.bv 0))) (onSecond t) =
      .let₁ (onNewest g) (.pair (Tm.rename (fun _ => 2) t) (.bv 0)) := by
  simp only [Tm.instantiate, Tm.bsubst_let₁, Tm.bsubst_pair, Tm.bsubst_bv]
  refine congrArg₂ Tm.let₁ ?_ (congrArg₂ Tm.pair (lift_rename_const (1 : Fin 3) t) rfl)
  refine bsubst_rename_const _ (1 : Fin 4) (0 : Fin 3) ?_ g
  rfl

theorem instantiate_right_schedule (g t : Tm Empty Φ 1) :
    Tm.instantiate (.let₁ (Tm.rename (fun _ => (2 : Fin 4)) g) (.pair (.bv 0) (.bv 1)))
        (onNewest t) =
      .let₁ (onSecond g) (.pair (.bv 0) (Tm.rename (fun _ => 1) t)) := by
  simp only [Tm.instantiate, Tm.bsubst_let₁, Tm.bsubst_pair, Tm.bsubst_bv]
  refine congrArg₂ Tm.let₁ ?_ (congrArg₂ Tm.pair rfl (lift_rename_const (0 : Fin 3) t))
  refine bsubst_rename_const _ (2 : Fin 4) (1 : Fin 3) ?_ g
  rfl

/-! ## Centrality -/

/-- `t ⋉ g = t ⋊ g` for a pure `t`, at the term level. -/
theorem pure_left_central {A B C D : τ} {t g : Tm Empty Φ 1}
    (ht : HasType Φ Γ₀ (.snoc .nil A) t B) (hpt : Pure pe t)
    (hg : HasType Φ Γ₀ (.snoc .nil C) g D) :
    Eqv pe Γ₀ (.snoc .nil (product A C))
      (.let₁ (rightTm t) (Tm.underBinder (leftTm g)))
      (.let₁ (leftTm g) (Tm.underBinder (rightTm t))) (product B D) := by
  rw [WhiskerProofs.underBinder_eq_onNewest, WhiskerProofs.underBinder_eq_onNewest]
  let Γ3 := ((BoundCtx.nil.snoc (product A C)).snoc A).snoc C
  have x : HasType Φ Γ₀ (.snoc .nil (product A C)) (.bv 0) (product A C) := .bv
  -- left schedule: `t` first
  have l1 := WhiskerProofs.after_destructuring pe x (rightBody_hasType (Z := C) ht)
    (leftTm_hasType (Z := B) hg)
  have l2 : Eqv pe Γ₀ Γ3 (.let₁ (rightBody t) (onNewest (leftTm g)))
      (.let₁ (onSecond t) (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest (leftTm g)))) (product B D) := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
      (.let₁ (rightBody_hasType (Z := C) ht) (onNewest_hasType (β := Γ3) (leftTm_hasType hg)))
      (.let₁ (onSecond_hasType ht) (.let₁ (.pair .bv (.bv (ι := 1)))
        (HasType.underBinder (onNewest_hasType (leftTm_hasType hg)))))
    rwa [WhiskerProofs.underBinder_onNewest] at e
  have l3 := WhiskerProofs.let_left_pair pe hg (HasType.bv (β := Γ3.snoc B) (ι := 0))
    (.bv (ι := 1)) .bv .bv
  rw [Tm.bsubst_bv_eq_rename (fun _ => 1) g] at l3
  have hk : HasType Φ Γ₀ (Γ3.snoc B) (.let₁ (onSecond g) (.pair (.bv 1) (.bv 0))) (product B D) :=
    .let₁ (onSecond_hasType hg) (.pair (.bv (ι := 1)) .bv)
  have l4 := LocallyNameless.Equiv.ax (pureEff := pe) (.structural (.letBeta (hpt.rename _)))
    (.let₁ (onSecond_hasType ht) hk) (HasType.instantiate hk (onSecond_hasType ht))
  rw [instantiate_left_schedule] at l4
  have lhs := l1.trans (LocallyNameless.Equiv.let₂ (.refl x) (l2.trans
    ((LocallyNameless.Equiv.let₁ (.refl (onSecond_hasType ht)) l3).trans l4)))
  -- right schedule: `g` first
  have r1 := WhiskerProofs.after_destructuring pe x (leftBody_hasType (Z := A) hg)
    (rightTm_hasType (Z := D) ht)
  have r2 : Eqv pe Γ₀ Γ3 (.let₁ (leftBody g) (onNewest (rightTm t)))
      (.let₁ (onNewest g) (.let₁ (.pair (.bv 2) (.bv 0)) (onNewest (rightTm t)))) (product B D) := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
      (.let₁ (leftBody_hasType (Z := A) hg) (onNewest_hasType (β := Γ3) (rightTm_hasType ht)))
      (.let₁ (onNewest_hasType hg) (.let₁ (.pair (.bv (ι := 2)) .bv)
        (HasType.underBinder (onNewest_hasType (rightTm_hasType ht)))))
    rwa [WhiskerProofs.underBinder_onNewest] at e
  have r3 := WhiskerProofs.let_right_pair pe ht (HasType.bv (β := Γ3.snoc D) (ι := 2))
    (.bv (ι := 0)) .bv .bv
  rw [Tm.bsubst_bv_eq_rename (fun _ => 2) t] at r3
  have hp : HasType Φ Γ₀ ((Γ3.snoc D).snoc B) (.pair (.bv 0) (.bv 1)) (product B D) :=
    .pair .bv (.bv (ι := 1))
  have ht2 : HasType Φ Γ₀ (Γ3.snoc D) (Tm.rename (fun _ => 2) t) B :=
    HasType.rename ⟨fun _ => 2, fun i => Fin.cases rfl (fun j => j.elim0) i⟩ ht
  have r4 : Eqv pe Γ₀ (Γ3.snoc D) (.let₁ (Tm.rename (fun _ => 2) t) (.pair (.bv 0) (.bv 1)))
      (.pair (Tm.rename (fun _ => 2) t) (.bv 0)) (product B D) :=
    .ax (.structural (.letBeta (hpt.rename _))) (.let₁ ht2 hp) (HasType.instantiate hp ht2)
  have rhs := r1.trans (LocallyNameless.Equiv.let₂ (.refl x) (r2.trans
    (LocallyNameless.Equiv.let₁ (.refl (onNewest_hasType hg)) (r3.trans r4))))
  exact lhs.trans rhs.symm

/-- `g ⋉ t = g ⋊ t` for a pure `t`, at the term level. -/
theorem pure_right_central {A B C D : τ} {t g : Tm Empty Φ 1}
    (ht : HasType Φ Γ₀ (.snoc .nil A) t B) (hpt : Pure pe t)
    (hg : HasType Φ Γ₀ (.snoc .nil C) g D) :
    Eqv pe Γ₀ (.snoc .nil (product C A))
      (.let₁ (rightTm g) (Tm.underBinder (leftTm t)))
      (.let₁ (leftTm t) (Tm.underBinder (rightTm g))) (product D B) := by
  rw [WhiskerProofs.underBinder_eq_onNewest, WhiskerProofs.underBinder_eq_onNewest]
  let Γ3 := ((BoundCtx.nil.snoc (product C A)).snoc C).snoc A
  have x : HasType Φ Γ₀ (.snoc .nil (product C A)) (.bv 0) (product C A) := .bv
  -- left schedule: `g` first
  have l1 := WhiskerProofs.after_destructuring pe x (rightBody_hasType (Z := A) hg)
    (leftTm_hasType (Z := D) ht)
  have l2 : Eqv pe Γ₀ Γ3 (.let₁ (rightBody g) (onNewest (leftTm t)))
      (.let₁ (onSecond g) (.let₁ (.pair (.bv 0) (.bv 1)) (onNewest (leftTm t)))) (product D B) := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
      (.let₁ (rightBody_hasType (Z := A) hg) (onNewest_hasType (β := Γ3) (leftTm_hasType ht)))
      (.let₁ (onSecond_hasType hg) (.let₁ (.pair .bv (.bv (ι := 1)))
        (HasType.underBinder (onNewest_hasType (leftTm_hasType ht)))))
    rwa [WhiskerProofs.underBinder_onNewest] at e
  have l3 := WhiskerProofs.let_left_pair pe ht (HasType.bv (β := Γ3.snoc D) (ι := 0))
    (.bv (ι := 1)) .bv .bv
  rw [Tm.bsubst_bv_eq_rename (fun _ => 1) t] at l3
  have hp : HasType Φ Γ₀ ((Γ3.snoc D).snoc B) (.pair (.bv 1) (.bv 0)) (product D B) :=
    .pair (.bv (ι := 1)) .bv
  have ht1 : HasType Φ Γ₀ (Γ3.snoc D) (Tm.rename (fun _ => 1) t) B :=
    HasType.rename ⟨fun _ => 1, fun i => Fin.cases rfl (fun j => j.elim0) i⟩ ht
  have l4 : Eqv pe Γ₀ (Γ3.snoc D) (.let₁ (Tm.rename (fun _ => 1) t) (.pair (.bv 1) (.bv 0)))
      (.pair (.bv 0) (Tm.rename (fun _ => 1) t)) (product D B) :=
    .ax (.structural (.letBeta (hpt.rename _))) (.let₁ ht1 hp) (HasType.instantiate hp ht1)
  have lhs := l1.trans (LocallyNameless.Equiv.let₂ (.refl x) (l2.trans
    (LocallyNameless.Equiv.let₁ (.refl (onSecond_hasType hg)) (l3.trans l4))))
  -- right schedule: `t` first
  have r1 := WhiskerProofs.after_destructuring pe x (leftBody_hasType (Z := C) ht)
    (rightTm_hasType (Z := B) hg)
  have r2 : Eqv pe Γ₀ Γ3 (.let₁ (leftBody t) (onNewest (rightTm g)))
      (.let₁ (onNewest t) (.let₁ (.pair (.bv 2) (.bv 0)) (onNewest (rightTm g)))) (product D B) := by
    have e := LocallyNameless.Equiv.ax (pureEff := pe) (.sequencing (.bindLet _ _ _))
      (.let₁ (leftBody_hasType (Z := C) ht) (onNewest_hasType (β := Γ3) (rightTm_hasType hg)))
      (.let₁ (onNewest_hasType ht) (.let₁ (.pair (.bv (ι := 2)) .bv)
        (HasType.underBinder (onNewest_hasType (rightTm_hasType hg)))))
    rwa [WhiskerProofs.underBinder_onNewest] at e
  have r3 := WhiskerProofs.let_right_pair pe hg (HasType.bv (β := Γ3.snoc B) (ι := 2))
    (.bv (ι := 0)) .bv .bv
  rw [Tm.bsubst_bv_eq_rename (fun _ => 2) g] at r3
  have hk : HasType Φ Γ₀ (Γ3.snoc B)
      (.let₁ (Tm.rename (fun _ => (2 : Fin 4)) g) (.pair (.bv 0) (.bv 1))) (product D B) :=
    .let₁ (HasType.rename ⟨fun _ => 2, fun i => Fin.cases rfl (fun j => j.elim0) i⟩ hg)
      (.pair .bv (.bv (ι := 1)))
  have r4 := LocallyNameless.Equiv.ax (pureEff := pe) (.structural (.letBeta (hpt.rename _)))
    (.let₁ (onNewest_hasType ht) hk) (HasType.instantiate hk (onNewest_hasType ht))
  rw [instantiate_right_schedule] at r4
  have rhs := r1.trans (LocallyNameless.Equiv.let₂ (.refl x) (r2.trans
    ((LocallyNameless.Equiv.let₁ (.refl (onNewest_hasType ht)) r3).trans r4)))
  exact lhs.trans rhs.symm

end Silmaril.Isotope.LetCase.Syntactic.PremonoidalProofs
