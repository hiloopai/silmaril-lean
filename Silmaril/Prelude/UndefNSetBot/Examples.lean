module

public import Silmaril.Prelude.UndefNSetBot.Thms
public import Silmaril.Prelude.UndefSet.Thms

/-! # Examples: the bottom-tagged lattice on empty, one- and two-point carriers

Boundary checks for `Silmaril.Prelude.UndefNSetBot`, side by side with the top-tagged
`UndefNSet` of `Silmaril.Prelude.UndefSet`, which is unchanged.
-/

public section

namespace Silmaril.UndefNSetBotExamples

open Silmaril

/-! ## The empty carrier: a two-point chain -/

/-- Two values: the marker below the ordinary full choice, which is also the ordinary `∅`. -/
example (x : UndefNSetBot Empty) : x = .undef ∨ x = .full := UndefNSetBot.eq_undef_or_eq_full x
example : (UndefNSetBot.defined NSet'.empty : UndefNSetBot Empty) = .full :=
  UndefNSetBot.defined_empty_eq_full
example : (UndefNSetBot.undef : UndefNSetBot Empty) < .defined NSet'.empty :=
  UndefNSetBot.undef_lt_defined_empty
example : (UndefNSetBot.undef : UndefNSetBot Empty) ≠ .defined NSet'.empty := nofun

/-- The chain is `false < true`, and the lattice laws hold there too. -/
example : UndefNSetBot.orderIsoBool (UndefNSetBot.full : UndefNSetBot Empty) = true := rfl
example : (UndefNSetBot.full ⊓ UndefNSetBot.full : UndefNSetBot Empty) = .full := inf_idem _
example : (UndefNSetBot.undef ⊓ UndefNSetBot.full : UndefNSetBot Empty) = .undef := rfl
example : (UndefNSetBot.undef ⊔ UndefNSetBot.full : UndefNSetBot Empty) = .full := rfl

/-- `Set Empty` has one point and `UndefNSetBot Empty` two: no isomorphism with the powerset, and
`toSet` collapses `undef` and `∅`. -/
example : ¬ Nonempty (UndefNSetBot Empty ≃ Set Empty) := UndefNSetBot.not_nonempty_equiv_set
example : (UndefNSetBot.undef : UndefNSetBot Empty).toSet = (UndefNSetBot.full).toSet :=
  Subsingleton.elim _ _

/-- On the empty carrier freeze is monotone: there is only one admissible set. -/
example : Monotone (UndefNSetBot.freeze : UndefNSetBot Empty → NSet' Empty) :=
  UndefNSetBot.freeze_monotone_iff.mpr inferInstance

/-! ## A one-point carrier -/

/-- On `Unit` the only admissible set is `univ`, so freezing `undef` to it stays monotone. -/
example : Monotone (UndefNSetBot.freeze : UndefNSetBot Unit → NSet' Unit) :=
  UndefNSetBot.freeze_monotone_iff.mpr inferInstance

/-- `Unit` is inhabited: `toSet` is an order isomorphism, `undef ↦ ∅`. -/
example : UndefNSetBot.orderIsoSet (UndefNSetBot.undef : UndefNSetBot Unit) = ∅ := rfl

/-! ## A two-point carrier: meets, the powerset, freeze -/

/-- Disjoint choices meet at `undef`: the bottom completes the missing intersection. -/
example : (UndefNSetBot.defined (NSet'.singleton true) ⊓
    UndefNSetBot.defined (NSet'.singleton false) : UndefNSetBot Bool) = .undef :=
  UndefNSetBot.inf_defined_eq_undef_iff.mpr ⟨⟨true⟩, by simp⟩

/-- Overlapping choices meet at their intersection. -/
example : (UndefNSetBot.full ⊓ UndefNSetBot.defined (NSet'.singleton true) :
    UndefNSetBot Bool) = .defined (NSet'.singleton true) :=
  UndefNSetBot.inf_defined_eq_defined_iff.mpr (by simp)

/-- The same pair has no lower bound at all in the top-tagged order. -/
example : ¬ ∃ z : UndefNSet Bool,
    z ≤ .defined (NSet'.singleton true) ∧ z ≤ .defined (NSet'.singleton false) :=
  UndefNSet.not_exists_lowerBound (Set.singleton_nonempty _) (by simp)

/-- Joins are unions; `undef` is their unit. -/
example : (UndefNSetBot.defined (NSet'.singleton true) ⊔ .undef : UndefNSetBot Bool) =
    .defined (NSet'.singleton true) := rfl

/-- Through `toSet`, meets and joins are `∩` and `∪`. -/
example (x y : UndefNSetBot Bool) : (x ⊓ y).toSet = x.toSet ∩ y.toSet := by simp
example (x y : UndefNSetBot Bool) : (x ⊔ y).toSet = x.toSet ∪ y.toSet := by simp

/-- `undef ≤ {true}` but `univ ⊄ {true}`: freezing the bottom to the full choice is not
monotone. -/
example : ¬ Monotone (UndefNSetBot.freeze : UndefNSetBot Bool → NSet' Bool) :=
  UndefNSetBot.freeze_not_monotone

/-- The top-tagged freeze, by contrast, is monotone on every carrier. -/
example : Monotone (UndefNSet.freeze : UndefNSet Bool → NSet' Bool) := UndefNSet.freeze_mono

/-- Freezing to the empty reading instead (`toSet`) is monotone, and below the freeze. -/
example : Monotone (UndefNSetBot.toSet : UndefNSetBot Bool → Set Bool) :=
  UndefNSetBot.orderIsoSet.monotone
example (x : UndefNSetBot Bool) : x.toSet ⊆ x.freeze' := UndefNSetBot.toSet_subset_freeze' x

end Silmaril.UndefNSetBotExamples
