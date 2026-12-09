module

public import Silmaril.Prelude.UndefFreeze.Thms

/-! # Examples: tagged carriers through the generic definedness and freeze API

Checks of `Silmaril.Prelude.UndefFreeze` on empty and small carriers. The one `local` instance
gives bare `Set α` an all-defined predicate for a single section, to state `ResultDefined` for
the plain-set targets; the library itself gives `Set α` no definedness.
-/

public section

namespace Silmaril.UndefFreezeExamples

open Silmaril Silmaril.Freeze

/-! ## Strata and the marker -/

example : IsDefined (UndefSet.defined (∅ : Set Bool)) := by simp
example : IsUndefined (UndefSet.undef : UndefSet Bool) := by simp
example : (undef : UndefNSet Bool) = UndefNSet.undef := by simp
example : IsUndefined (undef : UndefNSetBot Bool) := undef_not_defined
example : UniqueUndefined (UndefNSetBot Bool) := UndefNSetBot.uniqueUndefined
example (s : NSet' Bool) : IsDefined s := by simp

/-- On the empty carrier `.defined ∅` is defined and is not the marker, in both orders. -/
example : IsDefined (UndefSet.defined (∅ : Set Empty)) ∧
    UndefSet.defined (∅ : Set Empty) ≠ undef := ⟨trivial, nofun⟩
example : IsDefined (UndefNSetBot.defined (NSet'.empty : NSet' Empty)) ∧
    UndefNSetBot.defined (NSet'.empty : NSet' Empty) ≠ undef := ⟨trivial, nofun⟩

/-- The marker is a top in one order and a bottom in the other. -/
example : AboveDefined (undef : UndefNSet Bool) ∧ ¬ BelowDefined (undef : UndefNSet Bool) :=
  ⟨UndefNSet.aboveDefined_undef, UndefNSet.not_belowDefined_undef⟩
example : BelowDefined (undef : UndefNSetBot Bool) ∧ ¬ AboveDefined (undef : UndefNSetBot Bool) :=
  ⟨UndefNSetBot.belowDefined_undef, UndefNSetBot.not_aboveDefined_undef⟩

/-! ## Freeze through the generic operation -/

/-- `freeze` is the foundation's operation, for each target. -/
example : (freeze (undef : UndefSet Bool) : Set Bool) = Set.univ := rfl
example : (freeze (undef : UndefNSet Bool) : NSet' Bool) = NSet'.univ := rfl
example : (freeze (undef : UndefNSet Bool) : Set Bool) = Set.univ := rfl
example : (freeze (undef : UndefNSetBot Bool) : Set Bool) = Set.univ := rfl
example (s : Set Bool) : (freeze (UndefSet.defined s) : Set Bool) = s := rfl

/-- On the empty carrier the full choice is `∅`. -/
example : (freeze (undef : UndefSet Empty) : Set Empty) = ∅ :=
  Set.univ_eq_empty_iff.mpr inferInstance

/-- The generic inclusion law, instantiated. -/
example (s : NSet' Bool) : (freeze (UndefNSetBot.defined s) : NSet' Bool) = s :=
  freeze_inclusion UndefNSetBot.defined_injective UndefNSetBot.safeInclusion
    UndefNSetBot.fixesDefined s

/-- Into an admissible set, freezing makes `undef` defined. -/
example : ¬ PreservesUndefined (freeze : UndefNSet Bool → NSet' Bool) :=
  UndefNSet.not_preservesUndefined

/-- The strict conversion is a named function, under `Nonempty`. -/
example : ((undef : UndefNSetBot Bool).freezeStrict : Set Bool) = Set.univ := rfl

section LocalPlainSet

/-- For this section only: every plain set is defined. -/
local instance : HasDefinedness (Set Bool) := ⟨fun _ => True⟩

example : ResultDefined (Src := UndefSet Bool) (Dst := Set Bool) := fun _ => trivial
example : ResultDefined (Src := UndefNSetBot Bool) (Dst := Set Bool) := fun _ => trivial

end LocalPlainSet

/-! ## Monotonicity -/

example : Monotone (freeze : UndefSet Bool → Set Bool) := UndefSet.freeze_monotone
example : Monotone (freeze : UndefNSet Bool → Set Bool) := UndefNSet.freeze_monotone'

/-- The bottom-tagged freeze into `univ`: monotone on ordinary sets, not overall. -/
example : MonotoneOn (freeze : UndefNSetBot Bool → NSet' Bool) {x | IsDefined x} :=
  UndefNSetBot.freeze_monotoneOn_defined
example : ¬ Monotone (freeze : UndefNSetBot Bool → NSet' Bool) :=
  UndefNSetBot.freeze_not_monotone'
example : Monotone (freeze : UndefNSetBot Unit → NSet' Unit) :=
  UndefNSetBot.freeze_monotone_iff.mpr inferInstance

/-! ## Embeddings and relabelling -/

example : PreservesDefinedness (Undef.toUndefNSet : Undef Bool → UndefNSet Bool) :=
  Undef.preservesDefinedness_toUndefNSet
example : PreservesDefinedness ((UndefNSet.toUndefSet ∘ Undef.toUndefNSet) :
    Undef Bool → UndefSet Bool) :=
  UndefNSet.preservesDefinedness_toUndefSet.comp Undef.preservesDefinedness_toUndefNSet

/-- Top and bottom tags carry the same strata and freeze alike, with incompatible orders. -/
example : PreservesDefinedness (UndefNSet.equivBot : UndefNSet Empty → UndefNSetBot Empty) ∧
    ¬ Monotone (UndefNSet.equivBot : UndefNSet Empty → UndefNSetBot Empty) :=
  ⟨UndefNSet.preservesDefinedness_equivBot, UndefNSet.not_monotone_equivBot⟩

end Silmaril.UndefFreezeExamples
