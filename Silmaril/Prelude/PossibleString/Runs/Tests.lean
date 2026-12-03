module

import Silmaril.Prelude.PossibleString.Runs
meta import Silmaril.Prelude.PossibleString.Runs.Defs

namespace Silmaril.PossibleString.Runs.Tests

open Silmaril.PossibleString Silmaril.PossibleString.Runs

-- Empty support.
example : ofFinset ∅ = [] := ofFinset_empty
#guard ofFinset ∅ == []
example : normalize [⟨3, 3⟩, ⟨9, 2⟩] = [] := by decide

-- Consecutive points merge into one run, and a gap starts a new run.
-- `Finset.sort` does not reduce in the kernel, so the computation is checked by evaluation
-- (`#guard`) and the result is also proved from the specification (`eq_ofFinset_iff`).
#guard ofFinset {1, 2, 3, 7, 8, 10} == [⟨1, 4⟩, ⟨7, 9⟩, ⟨10, 11⟩]
example : ofFinset {1, 2, 3, 7, 8, 10} = [⟨1, 4⟩, ⟨7, 9⟩, ⟨10, 11⟩] :=
  ((eq_ofFinset_iff (by decide)).mpr fun x => by simp; omega).symm
example : Canonical [⟨1, 4⟩, ⟨7, 9⟩, ⟨10, 11⟩] := by decide +kernel
example : ¬ Canonical [⟨1, 4⟩, ⟨4, 9⟩] := by decide
example : ¬ Canonical [⟨1, 4⟩, ⟨6, 6⟩] := by decide

-- A sparse set at high addresses: the scan visits three points, not the addresses below them.
#guard ofFinset {2 ^ 64 + 5, 2 ^ 64, 2 ^ 64 + 1} ==
    [⟨2 ^ 64, 2 ^ 64 + 2⟩, ⟨2 ^ 64 + 5, 2 ^ 64 + 6⟩]
example : ofFinset {2 ^ 64 + 5, 2 ^ 64, 2 ^ 64 + 1} =
    [⟨2 ^ 64, 2 ^ 64 + 2⟩, ⟨2 ^ 64 + 5, 2 ^ 64 + 6⟩] :=
  ((eq_ofFinset_iff (by decide)).mpr fun x => by simp; omega).symm

-- Families: adjacent members merge, overlapping members merge, separated members stay apart.
example : normalize [⟨2, 5⟩, ⟨5, 7⟩] = [⟨2, 7⟩] := by decide
example : normalize [⟨5, 9⟩, ⟨2, 6⟩] = [⟨2, 9⟩] := by decide
example : normalize [⟨8, 10⟩, ⟨2, 5⟩, ⟨6, 7⟩] = [⟨2, 5⟩, ⟨6, 7⟩, ⟨8, 10⟩] := by decide
example : normalize [⟨2 ^ 64, 2 ^ 65⟩, ⟨0, 1⟩] = [⟨0, 1⟩, ⟨2 ^ 64, 2 ^ 65⟩] := by decide

-- Membership is decided without enumerating runs.
example : Covers [⟨0, 1⟩, ⟨2 ^ 64, 2 ^ 65⟩] (2 ^ 64 + 7) := by decide

end Silmaril.PossibleString.Runs.Tests
