module

import Silmaril.Formats.Sqlite.Zorder.Thms

open Silmaril.Formats.Sqlite.Zorder

set_option maxRecDepth 2048

private def twoAxes : Coordinates sqlBits 2 := fun i =>
  BitVec.ofNat _ (if i.val = 0 then 0x80000001 else 0x40000002)

private def twentyFourAxes : Coordinates sqlBits 24 := fun i =>
  BitVec.ofNat _ (if i.val = 14 then 4 else if i.val = 15 then 2 else if i.val = 0 then 1 else 0)

example : SqlDimension 2 ∧ SqlDimension 24 := by decide
example : axisWidth sqlBits (0 : Fin 2) = 32 ∧ axisWidth sqlBits (1 : Fin 2) = 31 := by decide
example : axisWidth sqlBits (14 : Fin 24) = 3 ∧ axisWidth sqlBits (15 : Fin 24) = 2 := by decide
example : position (14 : Fin 24) 2 = 62 ∧ position (15 : Fin 24) 2 = 63 := by decide

example : (interleave (by decide) twoAxes).toNat = 0x6000000000000009 := by decide
example : (extract (0x6000000000000009 : BitVec sqlBits) (1 : Fin 2)).toNat = 0x40000002 := by decide

example : (interleave (by decide) twentyFourAxes).toNat = 2 ^ 62 + 2 ^ 39 + 1 := by decide
example : (interleave (by decide) twentyFourAxes).getLsbD 62 = true := by decide
example : (interleave (by decide) twentyFourAxes).toNat.testBit 63 = false := by decide
example : (extract (BitVec.ofNat sqlBits (2 ^ 62 + 2 ^ 39 + 1)) (14 : Fin 24)).toNat = 4 := by decide
example : (extract (BitVec.ofNat sqlBits (2 ^ 62 + 2 ^ 39 + 1)) (15 : Fin 24)).toNat = 2 := by decide

#print axioms position_lt_iff
#print axioms extract_digit
#print axioms interleave_digit
#print axioms extract_interleave
#print axioms interleave_extract
#print axioms interleave_injective
