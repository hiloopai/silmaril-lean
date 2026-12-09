module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Packing.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Defs

/-! # Proofs: simultaneous substitution of an environment

Typing, pointwise congruence, and composition with renaming and with bound
substitution for `substAll`.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic.PackingProofs

open Silmaril.Isotope.LetCase.LocallyNameless (HasType Tm)

local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε) {ν ν' : Type}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-! ## Lifting typed and equivalent substitutions under a binder -/

theorem upSub_hasType [DecidableEq ν'] {Γ' : Ctx ν' τ} {n m : Nat} {β : BoundCtx τ n}
    {δ : BoundCtx τ m} {σ : Fin n → Tm ν' Φ m}
    (hσ : ∀ i, HasType Φ Γ' δ (σ i) (β.get i)) (A : τ) :
    ∀ i, HasType Φ Γ' (δ.snoc A) (Tm.upSub σ i) ((β.snoc A).get i) := fun i =>
  Fin.cases (motive := fun i => HasType Φ Γ' (δ.snoc A) (Tm.upSub σ i) ((β.snoc A).get i))
    .bv (fun j => (hσ j).lift) i

theorem upSub_equiv [DecidableEq ν'] {Γ' : Ctx ν' τ} {n m : Nat} {β : BoundCtx τ n}
    {δ : BoundCtx τ m}
    {σ σ' : Fin n → Tm ν' Φ m} (hσ : ∀ i, Eqv pe Γ' δ (σ i) (σ' i) (β.get i)) (A : τ) :
    ∀ i, Eqv pe Γ' (δ.snoc A) (Tm.upSub σ i) (Tm.upSub σ' i) ((β.snoc A).get i) := fun i =>
  Fin.cases
    (motive := fun i => Eqv pe Γ' (δ.snoc A) (Tm.upSub σ i) (Tm.upSub σ' i) ((β.snoc A).get i))
    (.refl .bv) (fun j => LocallyNameless.Equiv.lift (hσ j)) i

/-! ## Typing -/

/-- **Typing of environment substitution.** -/
theorem substAll_hasType [DecidableEq ν] [DecidableEq ν'] {Γ : Ctx ν τ} {Γ' : Ctx ν' τ} {n : Nat}
    {β : BoundCtx τ n} {t : Tm ν Φ n} {A : τ}
    (ht : HasType Φ Γ β t A) :
    ∀ {m : Nat} {δ : BoundCtx τ m} {ρ : ν → Tm ν' Φ m} {σ : Fin n → Tm ν' Φ m},
      (∀ {x B}, Γ.lookup x = some B → HasType Φ Γ' δ (ρ x) B) →
      (∀ i, HasType Φ Γ' δ (σ i) (β.get i)) → HasType Φ Γ' δ (substAll ρ σ t) A := by
  induction ht with
  | fv h => intro _ _ _ _ hρ _; exact hρ h
  | bv => intro _ _ _ _ _ hσ; exact hσ _
  | op _ ih => intro _ _ _ _ hρ hσ; exact .op (ih hρ hσ)
  | let₁ _ _ iha ihb =>
      intro _ _ _ _ hρ hσ
      exact .let₁ (iha hρ hσ) (ihb (fun h => (hρ h).lift) (upSub_hasType hσ _))
  | unit => intro _ _ _ _ _ _; exact .unit
  | pair _ _ iha ihb => intro _ _ _ _ hρ hσ; exact .pair (iha hρ hσ) (ihb hρ hσ)
  | let₂ _ _ iha ihc =>
      intro _ _ _ _ hρ hσ
      exact .let₂ (iha hρ hσ)
        (ihc (fun h => (hρ h).lift.lift) (upSub_hasType (upSub_hasType hσ _) _))
  | inl _ ih => intro _ _ _ _ hρ hσ; exact .inl (ih hρ hσ)
  | inr _ ih => intro _ _ _ _ hρ hσ; exact .inr (ih hρ hσ)
  | case _ _ _ ihe ihl ihr =>
      intro _ _ _ _ hρ hσ
      exact .case (ihe hρ hσ) (ihl (fun h => (hρ h).lift) (upSub_hasType hσ _))
        (ihr (fun h => (hρ h).lift) (upSub_hasType hσ _))
  | abort _ ih => intro _ _ _ _ hρ hσ; exact .abort (ih hρ hσ)

/-! ## Congruence -/

/-- **Pointwise equivalent environments give equivalent substitutions.** -/
theorem substAll_congr [DecidableEq ν] [DecidableEq ν'] {Γ : Ctx ν τ} {Γ' : Ctx ν' τ} {n : Nat}
    {β : BoundCtx τ n} {t : Tm ν Φ n} {A : τ}
    (ht : HasType Φ Γ β t A) :
    ∀ {m : Nat} {δ : BoundCtx τ m} {ρ ρ' : ν → Tm ν' Φ m} {σ σ' : Fin n → Tm ν' Φ m},
      (∀ {x B}, Γ.lookup x = some B → Eqv pe Γ' δ (ρ x) (ρ' x) B) →
      (∀ i, Eqv pe Γ' δ (σ i) (σ' i) (β.get i)) →
      Eqv pe Γ' δ (substAll ρ σ t) (substAll ρ' σ' t) A := by
  induction ht with
  | fv h => intro _ _ _ _ _ _ hρ _; exact hρ h
  | bv => intro _ _ _ _ _ _ _ hσ; exact hσ _
  | op _ ih => intro _ _ _ _ _ _ hρ hσ; exact .op (ih hρ hσ)
  | let₁ _ _ iha ihb =>
      intro _ _ _ _ _ _ hρ hσ
      exact .let₁ (iha hρ hσ)
        (ihb (fun h => LocallyNameless.Equiv.lift (hρ h)) (upSub_equiv pe hσ _))
  | unit => intro _ _ _ _ _ _ _ _; exact .unit
  | pair _ _ iha ihb => intro _ _ _ _ _ _ hρ hσ; exact .pair (iha hρ hσ) (ihb hρ hσ)
  | let₂ _ _ iha ihc =>
      intro _ _ _ _ _ _ hρ hσ
      exact .let₂ (iha hρ hσ)
        (ihc (fun h => LocallyNameless.Equiv.lift (LocallyNameless.Equiv.lift (hρ h)))
          (upSub_equiv pe (upSub_equiv pe hσ _) _))
  | inl _ ih => intro _ _ _ _ _ _ hρ hσ; exact .inl (ih hρ hσ)
  | inr _ ih => intro _ _ _ _ _ _ hρ hσ; exact .inr (ih hρ hσ)
  | case _ _ _ ihe ihl ihr =>
      intro _ _ _ _ _ _ hρ hσ
      exact .case (ihe hρ hσ)
        (ihl (fun h => LocallyNameless.Equiv.lift (hρ h)) (upSub_equiv pe hσ _))
        (ihr (fun h => LocallyNameless.Equiv.lift (hρ h)) (upSub_equiv pe hσ _))
  | abort _ ih => intro _ _ _ _ _ _ hρ hσ; exact .abort (ih hρ hσ)

/-! ## Composition -/

theorem substAll_ext {n m : Nat} {ρ ρ' : ν → Tm ν' Φ m} {σ σ' : Fin n → Tm ν' Φ m}
    (hρ : ∀ x, ρ x = ρ' x) (hσ : ∀ i, σ i = σ' i) (t : Tm ν Φ n) :
    substAll ρ σ t = substAll ρ' σ' t := by
  rw [funext hρ, funext hσ]

/-- Renaming after substitution renames the substituted terms. -/
theorem rename_substAll : {n m k : Nat} → (r : Fin m → Fin k) → (ρ : ν → Tm ν' Φ m) →
    (σ : Fin n → Tm ν' Φ m) → (t : Tm ν Φ n) →
    Tm.rename r (substAll ρ σ t) =
      substAll (fun x => Tm.rename r (ρ x)) (fun i => Tm.rename r (σ i)) t
  | _, _, _, _, _, _, .fv _ => rfl
  | _, _, _, _, _, _, .bv _ => rfl
  | _, _, _, r, ρ, σ, .op _ a => by simp only [substAll, Tm.rename_op, rename_substAll r ρ σ a]
  | _, _, _, r, ρ, σ, .let₁ a b => by
      simp only [substAll, Tm.rename_let₁, rename_substAll r ρ σ a, rename_substAll]
      congr 1
      refine substAll_ext (fun x => Tm.rename_lift r (ρ x)) (fun i => ?_) b
      exact Fin.cases rfl (fun j => Tm.rename_lift r (σ j)) i
  | _, _, _, _, _, _, .unit => rfl
  | _, _, _, r, ρ, σ, .pair a b => by
      simp only [substAll, Tm.rename_pair, rename_substAll r ρ σ a, rename_substAll r ρ σ b]
  | _, _, _, r, ρ, σ, .let₂ a c => by
      simp only [substAll, Tm.rename_let₂, rename_substAll r ρ σ a, rename_substAll]
      congr 1
      refine substAll_ext (fun x => ?_) (fun i => ?_) c
      · rw [Tm.rename_lift, Tm.rename_lift]
      · refine Fin.cases rfl (fun j => ?_) i
        refine Fin.cases rfl (fun k => ?_) j
        change Tm.rename _ (Tm.lift (Tm.lift (σ k))) = Tm.lift (Tm.lift (Tm.rename r (σ k)))
        rw [Tm.rename_lift, Tm.rename_lift]
  | _, _, _, r, ρ, σ, .inl a => by simp only [substAll, Tm.rename_inl, rename_substAll r ρ σ a]
  | _, _, _, r, ρ, σ, .inr a => by simp only [substAll, Tm.rename_inr, rename_substAll r ρ σ a]
  | _, _, _, r, ρ, σ, .case e l rr => by
      simp only [substAll, Tm.rename_case, rename_substAll r ρ σ e, rename_substAll]
      congr 1
      · refine substAll_ext (fun x => Tm.rename_lift r (ρ x)) (fun i => ?_) l
        exact Fin.cases rfl (fun j => Tm.rename_lift r (σ j)) i
      · refine substAll_ext (fun x => Tm.rename_lift r (ρ x)) (fun i => ?_) rr
        exact Fin.cases rfl (fun j => Tm.rename_lift r (σ j)) i
  | _, _, _, r, ρ, σ, .abort a => by simp only [substAll, Tm.rename_abort, rename_substAll r ρ σ a]

/-- Bound substitution after environment substitution substitutes into the
substituted terms. -/
theorem bsubst_substAll : {n m k : Nat} → (θ : Fin m → Tm ν' Φ k) → (ρ : ν → Tm ν' Φ m) →
    (σ : Fin n → Tm ν' Φ m) → (t : Tm ν Φ n) →
    Tm.bsubst θ (substAll ρ σ t) =
      substAll (fun x => Tm.bsubst θ (ρ x)) (fun i => Tm.bsubst θ (σ i)) t
  | _, _, _, _, _, _, .fv _ => rfl
  | _, _, _, _, _, _, .bv _ => rfl
  | _, _, _, θ, ρ, σ, .op _ a => by simp only [substAll, Tm.bsubst_op, bsubst_substAll θ ρ σ a]
  | _, _, _, θ, ρ, σ, .let₁ a b => by
      simp only [substAll, Tm.bsubst_let₁, bsubst_substAll θ ρ σ a, bsubst_substAll]
      congr 1
      refine substAll_ext (fun x => Tm.bsubst_lift θ (ρ x)) (fun i => ?_) b
      exact Fin.cases rfl (fun j => Tm.bsubst_lift θ (σ j)) i
  | _, _, _, _, _, _, .unit => rfl
  | _, _, _, θ, ρ, σ, .pair a b => by
      simp only [substAll, Tm.bsubst_pair, bsubst_substAll θ ρ σ a, bsubst_substAll θ ρ σ b]
  | _, _, _, θ, ρ, σ, .let₂ a c => by
      simp only [substAll, Tm.bsubst_let₂, bsubst_substAll θ ρ σ a, bsubst_substAll]
      congr 1
      refine substAll_ext (fun x => ?_) (fun i => ?_) c
      · rw [Tm.bsubst_lift, Tm.bsubst_lift]
      · refine Fin.cases rfl (fun j => ?_) i
        refine Fin.cases rfl (fun k => ?_) j
        change Tm.bsubst _ (Tm.lift (Tm.lift (σ k))) = Tm.lift (Tm.lift (Tm.bsubst θ (σ k)))
        rw [Tm.bsubst_lift, Tm.bsubst_lift]
  | _, _, _, θ, ρ, σ, .inl a => by simp only [substAll, Tm.bsubst_inl, bsubst_substAll θ ρ σ a]
  | _, _, _, θ, ρ, σ, .inr a => by simp only [substAll, Tm.bsubst_inr, bsubst_substAll θ ρ σ a]
  | _, _, _, θ, ρ, σ, .case e l r => by
      simp only [substAll, Tm.bsubst_case, bsubst_substAll θ ρ σ e, bsubst_substAll]
      congr 1
      · refine substAll_ext (fun x => Tm.bsubst_lift θ (ρ x)) (fun i => ?_) l
        exact Fin.cases rfl (fun j => Tm.bsubst_lift θ (σ j)) i
      · refine substAll_ext (fun x => Tm.bsubst_lift θ (ρ x)) (fun i => ?_) r
        exact Fin.cases rfl (fun j => Tm.bsubst_lift θ (σ j)) i
  | _, _, _, θ, ρ, σ, .abort a => by simp only [substAll, Tm.bsubst_abort, bsubst_substAll θ ρ σ a]

/-! ## Post-composition with a constructor -/

/-- `let₁ a (op f x₀)` is `op f a`. -/
theorem let_op {n : Nat} {β : BoundCtx τ n} {a : Tm Empty Φ n} {f : Φ}
    (ha : HasType Φ Γ₀ β a (instrSrc f)) :
    Eqv pe Γ₀ β (.let₁ a (.op f (.bv 0))) (.op f a) (instrTrg f) := by
  have e1 : Eqv pe Γ₀ β (.let₁ (.op f a) (.bv 0)) (.op f a) (instrTrg f) :=
    .ax (.structural (.letEta _)) (.let₁ (.op ha) .bv) (.op ha)
  have e2 : Eqv pe Γ₀ β (.let₁ (.op f a) (.bv 0)) (.let₁ a (.let₁ (.op f (.bv 0)) (.bv 0)))
      (instrTrg f) :=
    .ax (.sequencing (.bindOp _ _)) (.let₁ (.op ha) .bv) (.let₁ ha (.let₁ (.op .bv) .bv))
  have e3 : Eqv pe Γ₀ (β.snoc (instrSrc f)) (.let₁ (.op f (.bv 0)) (.bv 0)) (.op f (.bv 0))
      (instrTrg f) :=
    .ax (.structural (.letEta _)) (.let₁ (.op .bv) .bv) (.op .bv)
  exact (LocallyNameless.Equiv.let₁ (.refl ha) e3).symm.trans (e2.symm.trans e1)

/-- `let₁ a (inl x₀)` is `inl a`, by `caseBetaL` and `caseEta`. -/
theorem let_inl {n : Nat} {β : BoundCtx τ n} {a : Tm Empty Φ n} {A B : τ}
    (ha : HasType Φ Γ₀ β a A) :
    Eqv pe Γ₀ β (.let₁ a (.inl (.bv 0))) (.inl a) (coprod A B) :=
  (LocallyNameless.Equiv.ax (.structural (.caseBetaL _ _ _))
    (.case (A := A) (B := B) (.inl ha) (.inl .bv) (.inr .bv)) (.let₁ ha (.inl .bv))).symm.trans
    (.ax (.structural (.caseEta _)) (.case (A := A) (B := B) (.inl ha) (.inl .bv) (.inr .bv))
      (.inl ha))

/-- `let₁ b (inr x₀)` is `inr b`, by `caseBetaR` and `caseEta`. -/
theorem let_inr {n : Nat} {β : BoundCtx τ n} {b : Tm Empty Φ n} {A B : τ}
    (hb : HasType Φ Γ₀ β b B) :
    Eqv pe Γ₀ β (.let₁ b (.inr (.bv 0))) (.inr b) (coprod A B) :=
  (LocallyNameless.Equiv.ax (.structural (.caseBetaR _ _ _))
    (.case (A := A) (B := B) (.inr hb) (.inl .bv) (.inr .bv)) (.let₁ hb (.inr .bv))).symm.trans
    (.ax (.structural (.caseEta _)) (.case (A := A) (B := B) (.inr hb) (.inl .bv) (.inr .bv))
      (.inr hb))

end Silmaril.Isotope.LetCase.Syntactic.PackingProofs
