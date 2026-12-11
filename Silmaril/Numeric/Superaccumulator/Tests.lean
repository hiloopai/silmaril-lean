module

import Silmaril.Numeric.Superaccumulator.Defs

/-! # Exact reductions checked on packed words, including every status flag -/

namespace Silmaril.Numeric.Superaccumulator

open Ieee754

private def rn := RoundingMode.nearestTiesToEven
private def one : Binary64 := ⟨0x3ff0000000000000#_⟩
private def tiny : Binary64 := ⟨1#_⟩
private def top : Binary64 := ⟨0x7fefffffffffffff#_⟩
private def pz : Binary64 := ⟨0#_⟩
private def inf : Binary64 := ⟨0x7ff0000000000000#_⟩
private def nan : Binary64 := ⟨0x7ff8000000000000#_⟩
private def bad : Result Binary64 := ⟨nan, { invalidOperation := true }⟩

private theorem widths :
    termBits .binary16 .sum = 40 ∧ termBits .binary32 .sum = 277 ∧
    termBits .binary128 .sum = 32878 ∧
    width .binary64 .sum 0 = 2099 ∧ width .binary64 .dot 8 = 4200 ∧
    width .binary64 .dot 9 = 4201 := by decide +kernel

private theorem endpoints :
    scalarTerm (-tiny) = -1 ∧ dotTerm tiny tiny = 1 ∧
    scalarTerm top = (2 ^ 53 - 1) * 2 ^ 2045 := by decide +kernel

private theorem normalBoundary :
    sumWith rn [⟨0x000fffffffffffff#_⟩, tiny] = ⟨⟨0x0010000000000000#_⟩, {}⟩ :=
  by decide +kernel

-- Intermediate overflow or a lost subnormal would spoil the answer.
private theorem cancellation :
    sumWith rn [top, top, tiny, -top, -top] = ⟨tiny, {}⟩ := by decide +kernel

private theorem mergedProducts :
    ((dotState [(top, top), (tiny, one)]).merge (dotState [(-top, top)])).finish rn =
      ⟨tiny, {}⟩ := by decide +kernel

-- (1 + 2^-52)(1 - 2^-52) - 1 = -2^-104.
private theorem unroundedProduct :
    dotWith rn [(⟨0x3ff0000000000001#_⟩, ⟨0x3feffffffffffffe#_⟩), (-one, one)] =
      ⟨⟨0xb970000000000000#_⟩, {}⟩ := by decide +kernel

private def halfUlp : Binary64 := ⟨0x3ca0000000000000#_⟩

private theorem ties :
    sumWith rn [one, halfUlp] = ⟨one, { inexact := true }⟩ ∧
    sumWith .nearestTiesToAway [one, halfUlp] =
      ⟨⟨0x3ff0000000000001#_⟩, { inexact := true }⟩ := by decide +kernel

private theorem overflow :
    sumWith rn [top, top] = ⟨inf, { overflow := true, inexact := true }⟩ ∧
    dotWith .towardZero [(top, top)] =
      ⟨top, { overflow := true, inexact := true }⟩ := by decide +kernel

private theorem underflow :
    dotWith rn [(-tiny, tiny)] = ⟨-pz, { underflow := true, inexact := true }⟩ ∧
    dotWith .towardPositive [(tiny, tiny)] =
      ⟨tiny, { underflow := true, inexact := true }⟩ := by decide +kernel

private theorem zeros :
    sumWith .towardNegative [] = ⟨pz, {}⟩ ∧
    sumWith rn [-pz, -pz] = ⟨-pz, {}⟩ ∧
    dotWith rn [(pz, -one)] = ⟨-pz, {}⟩ ∧
    sumWith rn [-pz, pz] = ⟨pz, {}⟩ ∧
    sumWith .towardNegative [one, -one] = ⟨-pz, {}⟩ := by decide +kernel

private theorem infinities :
    dotWith rn [(inf, -one), (top, top)] = ⟨-inf, {}⟩ ∧
    sumWith rn [inf, -inf, nan] = bad ∧
    dotWith rn [(inf, pz), (nan, one)] = bad := by decide +kernel

private theorem nanClasses :
    sumWith rn [⟨0xfff8000000000001#_⟩, inf] = ⟨nan, {}⟩ ∧
    dotWith rn [(nan, ⟨0x7ff0000000000001#_⟩)] = bad := by decide +kernel

end Silmaril.Numeric.Superaccumulator
