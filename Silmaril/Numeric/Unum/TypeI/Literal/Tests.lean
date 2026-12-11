module

import Silmaril.Numeric.Unum.TypeI.Literal.Thms
meta import Silmaril.Numeric.Unum.TypeI.Literal.Defs

open Silmaril.Numeric.Unum.TypeI Silmaril.Numeric.Approx

private abbrev Small := Word ⟨1, 1⟩

-- Two exponent and two fraction bits. The last finite magnitude is 6.
example : (-1.25 : Small).kind = .point ∧ (-1.25 : Small).sign = true ∧
    (-1.25 : Small).near.toRat = 5 / 4 := by decide +kernel

example : (0.1 : Small).kind = .gap ∧ (0.1 : Small).near.toRat = 0 ∧
    (0.1 : Small).far.toRat = 1 / 4 := by decide +kernel

example : (-1.95 : Small).kind = .gap ∧ (-1.95 : Small).near.toRat = 7 / 4 ∧
    (-1.95 : Small).far.toRat = 2 := by decide +kernel

example : (6 : Small).kind = .point ∧ (6.01 : Small).kind = .ray ∧
    (-6.01 : Small).kind = .ray ∧ (-6.01 : Small).sign = true := by decide +kernel

example : (-0.0 : Small).sign = true ∧ (-0.0 : Small).kind = .point := by decide +kernel

-- The sign after 'e' affects the exponent. The leading minus reflects the interval.
example : (1.25e1 : Small).kind = .ray ∧ (1.25e-1 : Small).kind = .gap := by decide +kernel

example : (Literal.mk true 125 true 3).Contains (-1.25e-1 : Small) :=
  Word.notation_contains ⟨1, 1⟩ ⟨true, 125, true, 3⟩

-- Exercise the compiled search over a 144-bit magnitude field.
#guard (0.1 : Word ⟨4, 7⟩).kind == .gap
#guard (-1.25 : Word ⟨4, 7⟩).kind == .point

-- The singleton proof is also available to clients of the shared extractor.
example : IsPoint (-1.25 : Small) := by
  apply (Word.isPoint_notation ⟨1, 1⟩ ⟨true, 125, true, 2⟩).mpr
  exact ⟨5, by decide +kernel, by decide +kernel⟩

example : (Word.ofRat ⟨0, 0⟩ (-1 / 3)).kind = .gap := by decide +kernel
example : Word.ofDecimal ⟨1, 1⟩ (-125) (-2) = (-1.25 : Small) := by decide +kernel

-- The four exceptional words in the smallest environment.
example : [6, 14, 7, 15].map (fun n =>
    (Word.unpack? ⟨0, 0⟩ n).map (fun x => (-x).pack)) =
    [some 14, some 6, some 7, some 15] := by decide +kernel
