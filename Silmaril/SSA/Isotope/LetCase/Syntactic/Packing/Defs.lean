module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Values.Defs

/-! # Canonical packing of open terms into one-variable terms

`substAll ρ σ t` replaces every free name `x` of `t` by `ρ x` and every bound
index `i` by `σ i`. It is the simultaneous substitution of a whole
environment, landing in terms over any name universe; packing lands in closed
terms (`Tm Empty`). Under a binder the substitutions are lifted.

`pack Γ t` substitutes the projection paths of a packed environment variable
`x : ctx Γ × bound β`:

- a bound index `i` becomes `boundVarTm i`, which is `snd x` followed by `i`
  first projections and one second projection;
- a free name becomes its path `freeVarTm Γ x`, which is `fst x` followed by
  the path through the nested pairs of `Γ` (newest slot on the right). In
  the empty context every free name is mapped to `()`; no well-typed term
  has a free name there.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Syntactic

open Silmaril.Isotope.LetCase.LocallyNameless

variable {τ Φ : Type} [TypeFormers τ] [HasTy Φ τ]

/-- Simultaneous substitution of free names and bound indices, into terms over
another name universe. -/
def substAll {ν ν' : Type} : {n m : Nat} → (ν → Tm ν' Φ m) → (Fin n → Tm ν' Φ m) →
    Tm ν Φ n → Tm ν' Φ m
  | _, _, ρ, _, .fv x => ρ x
  | _, _, _, σ, .bv i => σ i
  | _, _, ρ, σ, .op f a => .op f (substAll ρ σ a)
  | _, _, ρ, σ, .let₁ a b =>
      .let₁ (substAll ρ σ a) (substAll (fun x => Tm.lift (ρ x)) (Tm.upSub σ) b)
  | _, _, _, _, .unit => .unit
  | _, _, ρ, σ, .pair a b => .pair (substAll ρ σ a) (substAll ρ σ b)
  | _, _, ρ, σ, .let₂ a c =>
      .let₂ (substAll ρ σ a)
        (substAll (fun x => Tm.lift (Tm.lift (ρ x))) (Tm.upSub (Tm.upSub σ)) c)
  | _, _, ρ, σ, .inl a => .inl (substAll ρ σ a)
  | _, _, ρ, σ, .inr a => .inr (substAll ρ σ a)
  | _, _, ρ, σ, .case e l r =>
      .case (substAll ρ σ e) (substAll (fun x => Tm.lift (ρ x)) (Tm.upSub σ) l)
        (substAll (fun x => Tm.lift (ρ x)) (Tm.upSub σ) r)
  | _, _, ρ, σ, .abort a => .abort (substAll ρ σ a)

/-- The projection path to the `i`-th newest component of a nested bound context. -/
def boundLookupTm : {n : Nat} → Fin n → Tm Empty Φ 1
  | _ + 1, i => Fin.cases sndTm (fun j => .let₁ fstTm (Tm.underBinder (boundLookupTm j))) i

/-- The projection path to a bound variable from the whole environment. -/
def boundVarTm {n : Nat} (i : Fin n) : Tm Empty Φ 1 :=
  .let₁ sndTm (Tm.underBinder (boundLookupTm i))

/-- The projection path to a free name inside a nested free context. -/
def ctxPathTm {ν : Type} [DecidableEq ν] : Ctx ν τ → ν → Tm Empty Φ 1
  | .nil, _ => .unit
  | .snoc Γ none _, x => .let₁ fstTm (Tm.underBinder (ctxPathTm Γ x))
  | .snoc Γ (some y) _, x =>
      if x = y then sndTm else .let₁ fstTm (Tm.underBinder (ctxPathTm Γ x))

/-- The projection path to a free name from the whole environment. -/
def freeVarTm {ν : Type} [DecidableEq ν] (Γ : Ctx ν τ) (x : ν) : Tm Empty Φ 1 :=
  .let₁ fstTm (Tm.underBinder (ctxPathTm Γ x))

/-- **Canonical packing**: substitute the environment projection paths. -/
def pack {ν : Type} [DecidableEq ν] (Γ : Ctx ν τ) {n : Nat} (t : Tm ν Φ n) : Tm Empty Φ 1 :=
  substAll (freeVarTm Γ) boundVarTm t

end Silmaril.Isotope.LetCase.Syntactic
