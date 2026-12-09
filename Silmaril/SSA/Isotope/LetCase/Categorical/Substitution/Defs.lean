module

public import Silmaril.SSA.Isotope.LetCase.Categorical.Defs

/-! # Substitution of exact LetCase derivations

`DerivSubst β δ σ` supplies an exact derivation for each image of a bound
substitution. `Derivation.bsubst` substitutes along it while keeping every
intermediate type, `Derivation.lift` weakens by a new newest slot, and
`Derivation.instantiate` opens the newest binder. These are the LetCase
counterparts of the LetIter definitions, without the `iter` case.
-/

@[expose] public section

universe u v w

namespace Silmaril.Isotope.LetCase.LocallyNameless

variable {τ : Type u} [TypeFormers τ] {ν : Type w} [DecidableEq ν]
  {Φ : Type v} [HasTy Φ τ] {Γ : Ctx ν τ}

/-- The typed images of a bound substitution, retaining their exact derivations. -/
abbrev DerivSubst {n m : Nat} (β : BoundCtx τ n) (δ : BoundCtx τ m)
    (σ : Fin n → Tm ν Φ m) : Type (max u v w) :=
  (i : Fin n) → Derivation Φ Γ δ (σ i) (β.get i)

namespace Derivation

/-- Insert an extra newest bound slot. -/
def lift {n : Nat} {β : BoundCtx τ n} {t : Tm ν Φ n} {A B : τ}
    (d : Derivation Φ Γ β t A) : Derivation Φ Γ (.snoc β B) t.lift A :=
  d.rename (BoundCtx.Renaming.succ β B)

end Derivation

namespace DerivSubst

/-- Lift a substitution under a binder, retaining the new variable. -/
def up {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    {σ : Fin n → Tm ν Φ m} (s : DerivSubst (Γ := Γ) β δ σ) (A : τ) :
    DerivSubst (Γ := Γ) (.snoc β A) (.snoc δ A) (Tm.upSub σ) :=
  Fin.cases .bv (fun i => (s i).lift)

end DerivSubst

namespace Derivation

/-- Apply a bound substitution at its supplied exact derivations. -/
def bsubst {n m : Nat} {β : BoundCtx τ n} {δ : BoundCtx τ m}
    {σ : Fin n → Tm ν Φ m} (s : DerivSubst (Γ := Γ) β δ σ) :
    {t : Tm ν Φ n} → {A : τ} → Derivation Φ Γ β t A →
      Derivation Φ Γ δ (t.bsubst σ) A
  | _, _, .fv h => .fv h
  | _, _, .bv (ι := i) => s i
  | _, _, .op h => .op (bsubst s h)
  | _, _, .let₁ h k => .let₁ (bsubst s h) (bsubst (s.up _) k)
  | _, _, .unit => .unit
  | _, _, .pair h k => .pair (bsubst s h) (bsubst s k)
  | _, _, .let₂ h k => .let₂ (bsubst s h) (bsubst ((s.up _).up _) k)
  | _, _, .inl h => .inl (bsubst s h)
  | _, _, .inr h => .inr (bsubst s h)
  | _, _, .case h l r => .case (bsubst s h) (bsubst (s.up _) l) (bsubst (s.up _) r)
  | _, _, .abort h => .abort (bsubst s h)

/-- Instantiate the newest bound slot and keep the earlier variables. -/
def instantiate {n : Nat} {β : BoundCtx τ n} {A B : τ}
    {a : Tm ν Φ n} {b : Tm ν Φ (n + 1)}
    (db : Derivation Φ Γ (.snoc β A) b B) (da : Derivation Φ Γ β a A) :
    Derivation Φ Γ β (Tm.instantiate b a) B :=
  db.bsubst (σ := Fin.cases a (fun i => .bv i)) (Fin.cases da (fun _ => .bv))

end Derivation

end Silmaril.Isotope.LetCase.LocallyNameless
