module

import Silmaril.Numeric.Unum.TypeI.Thms

open Silmaril.Numeric.Unum.TypeI

private def kind? (E : Env) (n : Nat) := (Word.unpack? E n).map Word.kind

-- The smallest environment has no width bits. Exercise every magnitude and ubit.
example : (List.range 8).map (kind? ⟨0, 0⟩) =
    [some .point, some .gap, some .point, some .gap,
     some .point, some .ray, some .infinity, some .nan] := by decide +kernel

-- A short all-ones magnitude is finite, even in an environment with a longer maximum.
example : kind? ⟨1, 1⟩ 0b011000 = some .point := by decide +kernel
example : kind? ⟨1, 1⟩ 0b011100 = some .ray := by decide +kernel
example : Word.unpack? ⟨1, 1⟩ 0b1000000 = none := by decide +kernel

-- Subnormal-to-normal and normal-to-normal carries.
example : (Word.magnitude 2 2 0 4).toRat = 1 := by decide +kernel
example : (Word.magnitude 2 2 1 4).toRat = 2 := by decide +kernel

-- Gustafson (2016), §1, Fig. 1. The 29 bits describe an interval containing 6.022 × 10^23.
private def fig1 : Word ⟨3, 4⟩ :=
  ⟨false, 8, 12, 205, 4065, true, by decide, by decide, by decide, by decide⟩

example : fig1.pack = 0b01100110111111110000111111011 ∧ fig1.width = 29 ∧
    fig1.kind = .gap := by decide +kernel

example : fig1.near.toRat < 602200000000000000000000 ∧
    602200000000000000000000 < fig1.far.toRat := by decide +kernel
