module

import Silmaril.Formats.Parser.Thms

namespace Silmaril.Formats.Parser.Examples

open Silmaril.Formats.Parser Silmaril.Formats.Tokenization

private def one : ParseRel Bool := fun bytes ast =>
  (ast = false ∧ bytes = [0x00]) ∨ (ast = true ∧ bytes = [0x01])

private def alternate : ParseRel Bool := fun bytes ast => ast = true ∧ bytes = [0x00]

example : accepts one [0x00] := by
  exact ⟨false, Or.inl ⟨rfl, rfl⟩⟩

example : parses (fallback one alternate) [0x00] = parses one [0x00] := by
  apply fallback_eq_of_accepts
  exact ⟨false, Or.inl ⟨rfl, rfl⟩⟩

example : parses (fallback one alternate) [0x02] = parses alternate [0x02] := by
  apply Set.ext
  intro ast
  constructor
  · intro h
    rcases h with h | ⟨hn, h⟩
    · exact False.elim (by simp [one] at h)
    · exact h
  · intro h
    exact Or.inr ⟨by simp [accepts, parses, one], h⟩

example : map (fun b : Bool => if b then 1 else 0) one =
    map (fun b : Bool => if b then 1 else 0) one := rfl

example : identity [0x2A] [0x2A] := rfl

end Silmaril.Formats.Parser.Examples
