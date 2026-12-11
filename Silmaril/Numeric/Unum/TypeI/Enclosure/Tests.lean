module

import Silmaril.Numeric.Unum.TypeI.Enclosure.Thms
import Silmaril.Numeric.Approx.Core.Thms

open Silmaril.Numeric.Unum.TypeI Silmaril.Numeric.Approx

-- Four-bit environment. The sign selects which side of zero is open.
private def tiny (s u : Bool) : Word ⟨0, 0⟩ :=
  ⟨s, 1, 1, 0, 0, u, by decide, by decide, by decide, by decide⟩

example : enclose (tiny true false) = enclose (tiny false false) := by
  rw [Word.enclose_point _ (by decide +kernel), Word.enclose_point _ (by decide +kernel)]
  congr 2

example : enclose (tiny true true) = Value.finite '' Set.Ioo (-1 : ℝ) 0 := by
  have a : (tiny true true).near.toRat = 0 := by decide +kernel
  have b : (tiny true true).far.toRat = 1 := by decide +kernel
  rw [Word.enclose_gap _ (by decide +kernel)]
  simp only [Dyadic.toReal, a, b, Rat.cast_zero, Rat.cast_one, neg_zero]
  rfl

private def ray : Word ⟨0, 0⟩ := {tiny false true with exp := 1, he := by decide}

example : enclose ray = Value.finite '' Set.Ioi (2 : ℝ) := by
  have a : ray.near.toRat = 2 := by decide +kernel
  rw [Word.enclose_ray _ (by decide +kernel)]
  simp only [Dyadic.toReal, a, Rat.cast_ofNat]
  rfl

example : ¬ IsPoint ray := by
  rw [Word.isPoint_iff]
  decide +kernel
