module

public import Silmaril.Prelude.Marker.Thms

/-! # Examples: `Poison` and `Uninit`

The two markers are separate types with decidable equality. The shape equivalences relabel
markers, but a model that holds both keeps them apart.
-/

public section

namespace Silmaril.MarkerExamples

open Silmaril

/-! ## Constructors, map and decidable equality -/

example : (Poison.defined 3 : Poison Nat) ≠ .poison := by decide
example : (Uninit.defined 3 : Uninit Nat) ≠ .uninit := by decide
example : (Poison.defined 3 : Poison Nat).map (· + 1) = .defined 4 := rfl
example : (Uninit.uninit : Uninit Nat).map (· + 1) = .uninit := rfl
example (x : Poison Nat) : x.map id = x := by simp
example : (Poison.poison : Poison Nat).elim 0 (· + 1) = 0 := rfl

/-! ## A model with both markers distinguishes them

In `Poison (Uninit Nat)` a poisoned value and a defined-but-uninitialised one are different
values, and an ordinary value is neither. -/

example : (Poison.poison : Poison (Uninit Nat)) ≠ .defined .uninit := by decide
example : (Poison.defined (.defined 0) : Poison (Uninit Nat)) ≠ .defined .uninit := by decide

/-! ## Interpretation-only relabelling

Reading either marker as `Undef.undef` is an explicit choice. Composing the two readings sends
`poison` to `uninit`: a relabelling of shape, not a claim that the markers mean the same. -/

example : Poison.equivUndef (Poison.poison : Poison Nat) = .undef := rfl
example : Uninit.equivUndef (Uninit.uninit : Uninit Nat) = .undef := rfl
example :
    (Poison.equivUndef.trans Uninit.equivUndef.symm) (Poison.poison : Poison Nat) = .uninit :=
  rfl
example (f : Nat → Nat) (x : Poison Nat) :
    Poison.equivOption (x.map f) = (Poison.equivOption x).map f :=
  Poison.equivOption_map f x

/-! ## Recognition on the nominal carriers

Each carrier recognises exactly its own constructor, decidably and with no `DecidableEq` on the
payload. -/

/-- A payload type without decidable equality. -/
example : IsPoison (Poison.poison : Poison (Nat → Nat)) := by decide
example : ¬ IsPoison (Poison.defined id : Poison (Nat → Nat)) := by decide
example : IsUninit (Uninit.uninit : Uninit (Nat → Nat)) := by decide
example : (HasPoison.poison : Poison Nat) = .poison := by simp
example : (HasUninit.uninit : Uninit Nat) = .uninit := by simp

/-- In `Poison (Uninit Nat)` only the outer carrier is recognised as poison; the inner `uninit`
is an ordinary value of the outer carrier. -/
example : ¬ IsPoison (Poison.defined Uninit.uninit : Poison (Uninit Nat)) := by decide

end Silmaril.MarkerExamples
