module

public import Silmaril.Prelude.Definedness.Copy.Thms

/-! # Set-indexed copies: examples

`small = {n | n < 5}` and `medium = {n | n < 10}`. The identity on values from the `small` copy
to the `medium` copy preserves the defined stratum but not the undefined one; for the
`UndefinedIn` copies the roles swap.
-/

@[expose] public section

namespace Silmaril.CopyExamples

open Silmaril

/-- Values below 5. -/
def small : Set ℕ := {n | n < 5}

/-- Values below 10. -/
def medium : Set ℕ := {n | n < 10}

theorem small_subset_medium : small ⊆ medium := fun n (h : n < 5) => show n < 10 by omega

example : IsDefined ((DefinedIn.equiv small).symm 3) := show 3 < 5 by omega

example : IsUndefined ((DefinedIn.equiv small).symm 7) := show ¬ (7 < 5) by omega

example : PreservesDefined (DefinedIn.map small medium) :=
  DefinedIn.preservesDefined_map_iff.2 small_subset_medium

example : ¬ PreservesUndefined (DefinedIn.map small medium) := fun h =>
  absurd (DefinedIn.preservesUndefined_map_iff.1 h (show 7 < 10 by omega))
    (fun h : 7 < 5 => by omega)

example : PreservesUndefined (UndefinedIn.map small medium) :=
  UndefinedIn.preservesUndefined_map_iff.2 small_subset_medium

example : PreservesDefined (DefinedIn.map medium small) ↔ medium ⊆ small :=
  DefinedIn.preservesDefined_map_iff

example : PreservesDefinedness (UndefinedIn.equivDefinedInCompl small) :=
  UndefinedIn.preservesDefinedness_equivDefinedInCompl small

end Silmaril.CopyExamples
