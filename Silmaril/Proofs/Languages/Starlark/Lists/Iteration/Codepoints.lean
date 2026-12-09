module

public import Silmaril.Languages.Starlark.Lists.Iteration.Codepoints.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.Iteration

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration

theorem prefix_iff (cursor : RuneCursor) (c : Char) :
    RunePrefix cursor c ↔ cursor.source.utf8DecodeChar? cursor.offset = some c := by
  rw [ByteArray.utf8DecodeChar?_eq_utf8DecodeChar?_extract]
  refine ⟨?_, ByteArray.exists_of_utf8DecodeChar?_eq_some⟩
  rintro ⟨tail, spelling⟩
  rw [spelling, ByteArray.utf8DecodeChar?_utf8EncodeChar_append]

theorem runeSteps_iff (cursor : RuneCursor) (out : Option (Char × RuneCursor)) :
    RuneSteps cursor out ↔ cursor.advance = out := by
  constructor
  · intro ran
    cases ran with
    | exhausted endOfInput => simp [RuneCursor.advance, Nat.not_lt.mpr endOfInput]
    | scalar inBounds pref => simp [RuneCursor.advance, inBounds, (prefix_iff ..).mp pref]
    | malformed inBounds invalid =>
      have failure : cursor.source.utf8DecodeChar? cursor.offset = none := by
        cases read : cursor.source.utf8DecodeChar? cursor.offset with
        | none => rfl
        | some c => exact (invalid c ((prefix_iff ..).mpr read)).elim
      simp [RuneCursor.advance, inBounds, failure]
  · rintro rfl
    by_cases inBounds : cursor.offset < cursor.source.size
    · cases decoded : cursor.source.utf8DecodeChar? cursor.offset with
      | some c => simpa [RuneCursor.advance, inBounds, decoded] using
          RuneSteps.scalar inBounds ((prefix_iff cursor c).mpr decoded)
      | none =>
        have noPrefix (c : Char) (pref : RunePrefix cursor c) : False :=
          by cases decoded.symm.trans ((prefix_iff cursor c).mp pref)
        simpa [RuneCursor.advance, inBounds, decoded] using RuneSteps.malformed inBounds noPrefix
    · simpa [RuneCursor.advance, inBounds] using RuneSteps.exhausted (Nat.le_of_not_lt inBounds)

private theorem collects_eq {ordinal cursor out} (ran : RuneCollects ordinal cursor out) (acc : List Value) :
    RuneCursor.collect.go ordinal cursor acc = acc.reverse ++ out := by
  induction ran generalizing acc with
  | done step => rw [RuneCursor.collect.go, (runeSteps_iff ..).mp step]; simp
  | next step _ ih =>
    rw [RuneCursor.collect.go, (runeSteps_iff ..).mp step]
    simp [ih, List.reverse_cons, List.append_assoc]

private theorem collects_total (ordinal : Bool) (cursor : RuneCursor) : ∃ out, RuneCollects ordinal cursor out := by
  cases step : cursor.advance with
  | none => exact ⟨_, .done ((runeSteps_iff ..).mpr step)⟩
  | some result =>
    obtain ⟨c, rest⟩ := result
    obtain ⟨_, more⟩ := collects_total ordinal rest
    exact ⟨_, .next ((runeSteps_iff ..).mpr step) more⟩
termination_by cursor.bytesLeft
decreasing_by exact cursor.advance_decreases step

theorem runeCollects_iff (ordinal : Bool) (cursor : RuneCursor) (out : List Value) :
    RuneCollects ordinal cursor out ↔ cursor.collect ordinal = out := by
  have eq {out} (ran : RuneCollects ordinal cursor out) : cursor.collect ordinal = out := by
    simpa [RuneCursor.collect] using collects_eq ran []
  refine ⟨eq, fun equal => ?_⟩
  obtain ⟨_, ran⟩ := collects_total ordinal cursor
  exact ((eq ran).symm.trans equal) ▸ ran

private theorem tests_eq {ordinal stop cursor out} (ran : RuneTests ordinal stop cursor out) :
    cursor.test ordinal stop = out := by
  induction ran with
  | done step => rw [RuneCursor.test, (runeSteps_iff ..).mp step]
  | decisive step yes => rw [RuneCursor.test, (runeSteps_iff ..).mp step]; simp [yes]
  | next step no _ ih => rw [RuneCursor.test, (runeSteps_iff ..).mp step]; simp [no, ih]

private theorem tests_total (ordinal stop : Bool) (cursor : RuneCursor) :
    RuneTests ordinal stop cursor (cursor.test ordinal stop) := by
  rw [RuneCursor.test]
  cases read : cursor.advance with
  | none => exact .done ((runeSteps_iff ..).mpr read)
  | some result =>
    obtain ⟨c, rest⟩ := result
    by_cases decisive : runeTruth ordinal c = stop
    · simp only [decisive, ite_true]; exact .decisive ((runeSteps_iff ..).mpr read) decisive
    · simp only [decisive, ite_false]; exact .next ((runeSteps_iff ..).mpr read) decisive (tests_total ordinal stop rest)
termination_by cursor.bytesLeft
decreasing_by exact cursor.advance_decreases read

theorem runeTests_iff (ordinal stop : Bool) (cursor : RuneCursor) (out : Bool) :
    RuneTests ordinal stop cursor out ↔ cursor.test ordinal stop = out :=
  ⟨tests_eq, fun eq => eq ▸ tests_total ordinal stop cursor⟩

end Silmaril.Proofs.Languages.Starlark.Lists.Iteration
