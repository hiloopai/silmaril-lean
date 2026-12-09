module

public import Silmaril.Languages.Starlark.Lists.Iteration.Sequential.Defs
import Silmaril.Languages.Starlark.Lists.Iteration.Codepoints.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.Iteration

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration

theorem sequentialSteps_iff (cursor : SequentialCursor) (out : Option (Value × SequentialCursor)) :
    SequentialSteps cursor out ↔ cursor.advance = out := by
  constructor
  · intro h
    cases h with
    | countedEnd h | countedNext h => simp [SequentialCursor.advance, h]
    | runeEnd h | runeNext h => simp [SequentialCursor.advance, (runeSteps_iff ..).mp h]
  · rintro rfl
    cases cursor with
    | counted cursor =>
      rw [SequentialCursor.advance]
      cases h : cursor.advance with
      | none => exact .countedEnd h
      | some pair => obtain ⟨_, _⟩ := pair; exact .countedNext h
    | runes ordinal cursor =>
      rw [SequentialCursor.advance]
      cases h : cursor.advance with
      | none => exact .runeEnd ((runeSteps_iff ..).mpr h)
      | some pair => obtain ⟨_, _⟩ := pair; exact .runeNext ((runeSteps_iff ..).mpr h)

end Silmaril.Proofs.Languages.Starlark.Lists.Iteration
