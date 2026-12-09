module

public import Silmaril.SSA.Isotope.LetCase.Ordered.Defs
public import Silmaril.Raw.SSA.Isotope.Morphism.Instructions.LetCase

/-! # Primitive-identification theories

A `Collapse` is an idempotent, type-preserving renaming `map` of primitives.
It chooses a representative `map f` for each primitive `f`. Its
identification theory `identTheory c` relates `op f t` and `op (map f) t` in
both directions, for every argument `t` and in every bound context. It is
nonempty as soon as there is a primitive, and closed under substitution.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Ordered.Identify

open Silmaril.Isotope.LetCase.LocallyNameless (Tm TypedRelation)

variable {α : Type} (Φ : Type) [HasTy Φ (Ty α)]

/-- An idempotent, type-preserving renaming of primitives. -/
structure Collapse where
  map : Φ → Φ
  idem : ∀ f, map (map f) = map f
  source : ∀ f, instrSrc (τ := Ty α) (map f) = instrSrc f
  target : ∀ f, instrTrg (τ := Ty α) (map f) = instrTrg f

variable {Φ}

/-- Identify each primitive with its representative, in both directions. -/
def identTheory (c : Collapse (α := α) Φ) : TypedRelation Empty Φ (Ty α) :=
  fun {n} _ a b _ => ∃ (f : Φ) (t : Tm Empty Φ n),
    (a = .op f t ∧ b = .op (c.map f) t) ∨ (a = .op (c.map f) t ∧ b = .op f t)

/-- Replace every primitive by its representative. -/
abbrev collapse (c : Collapse (α := α) Φ) {n : Nat} (t : Tm Empty Φ n) : Tm Empty Φ n :=
  Tm.mapInstr c.map t

end Silmaril.Isotope.LetCase.Ordered.Identify
