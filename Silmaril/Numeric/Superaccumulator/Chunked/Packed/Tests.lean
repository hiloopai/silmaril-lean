module

import Silmaril.Numeric.Superaccumulator.Chunked.Packed.Thms

/-! Compare limb execution, dense execution and decoded delivery, including the complete flags. -/

namespace Silmaril.Numeric.Superaccumulator.Chunked.Packed

open Ieee754

private def rn := RoundingMode.nearestTiesToEven
private def one : Binary64 := ⟨0x3ff0000000000000#_⟩
private def next : Binary64 := ⟨0x3ff0000000000001#_⟩
private def halfUlp : Binary64 := ⟨0x3ca0000000000000#_⟩
private def tiny : Binary64 := ⟨1#_⟩
private def largest : Binary64 := ⟨0x7fefffffffffffff#_⟩
private def pz : Binary64 := ⟨0#_⟩
private def inf : Binary64 := ⟨0x7ff0000000000000#_⟩
private def qnan : Binary64 := ⟨0xfff8000000000001#_⟩
private def snan : Binary64 := ⟨0x7ff0000000000001#_⟩
private def nan : Binary64 := ⟨0x7ff8000000000000#_⟩
private def invalid : Result Binary64 := ⟨nan, { invalidOperation := true }⟩

private def SumCheck (m : RoundingMode) (t : Plan Binary64) (y : Result Binary64) : Prop :=
  t.finish? 32 66 ofScalar m = some y ∧ sumWith m t.inputs = y ∧
    Binary.deliver .binary64 m (reference m (t.inputs.map scalarSpec)) = y
  deriving Decidable

private def DotCheck (m : RoundingMode) (t : Plan (Binary64 × Binary64))
    (y : Result Binary64) : Prop :=
  t.finish? 32 132 ofPair m = some y ∧ dotWith m t.inputs = y ∧
    Binary.deliver .binary64 m (reference m (t.inputs.map productSpec)) = y
  deriving Decidable

private theorem sizes :
    lowWords .binary32 .sum 32 (2 ^ 42) = 9 ∧
    lowWords .binary64 .sum 32 (2 ^ 45) = 66 ∧
    lowWords .binary64 .sum 32 (2 ^ 45 + 1) = 67 ∧
    lowWords .binary64 .dot 32 (2 ^ 59) = 132 := by decide +kernel

-- Two 32-bit words suffice for this binary16 cancellation on the least-quantum grid.
private def halfInputs : List Binary16 := [⟨0x7bff#_⟩, ⟨1#_⟩, ⟨0xfbff#_⟩]

private theorem sizedList :
    sumWith? 32 (lowWords .binary16 .sum 32 halfInputs.length) rn halfInputs =
      some ⟨⟨1#_⟩, {}⟩ := by decide +kernel

private theorem ties :
    SumCheck rn (.join (.block [one]) (.block [halfUlp])) ⟨one, { inexact := true }⟩ ∧
    SumCheck .nearestTiesToAway (.block [one, halfUlp]) ⟨next, { inexact := true }⟩ :=
  by decide +kernel

private theorem cancellation :
    SumCheck rn (.join (.block [largest, largest, tiny]) (.block [-largest, -largest]))
      ⟨tiny, {}⟩ := by decide +kernel

-- The products exceed the finite range before cancellation. The middle term survives.
private def products : Plan (Binary64 × Binary64) :=
  .join (.block [(largest, largest), (tiny, one)]) (.block [(-largest, largest)])

private theorem mergedProducts : DotCheck rn products ⟨tiny, {}⟩ := by decide +kernel

-- (1 + 2^-52)(1 - 2^-52) - 1 = -2^-104.
private theorem exactProduct :
    DotCheck rn (.block [(next, ⟨0x3feffffffffffffe#_⟩), (-one, one)])
      ⟨⟨0xb970000000000000#_⟩, {}⟩ := by decide +kernel

private theorem deliveryLimits :
    SumCheck .towardZero (.block [largest, largest])
      ⟨largest, { overflow := true, inexact := true }⟩ ∧
    DotCheck rn (.block [(-tiny, tiny)]) ⟨-pz, { underflow := true, inexact := true }⟩ ∧
    DotCheck .towardPositive (.block [(tiny, tiny)])
      ⟨tiny, { underflow := true, inexact := true }⟩ := by decide +kernel

private theorem zeros :
    SumCheck .towardNegative (.block []) ⟨pz, {}⟩ ∧
    SumCheck rn (.join (.block [-pz]) (.block [-pz])) ⟨-pz, {}⟩ ∧
    SumCheck rn (.block [pz, -pz]) ⟨pz, {}⟩ ∧
    SumCheck .towardNegative (.join (.block [one]) (.block [-one])) ⟨-pz, {}⟩ ∧
    DotCheck rn (.block [(pz, -one)]) ⟨-pz, {}⟩ := by decide +kernel

private theorem nonfinite :
    SumCheck rn (.block [qnan, inf]) ⟨nan, {}⟩ ∧
    DotCheck rn (.join (.block [(inf, -one)]) (.block [(largest, largest)]))
      ⟨-inf, {}⟩ := by decide +kernel

private theorem invalidAcrossBlocks :
    SumCheck rn (.join (.block [inf, qnan]) (.block [-inf])) invalid ∧
    DotCheck rn (.join (.block [(qnan, one)]) (.block [(pz, inf)])) invalid ∧
    DotCheck rn (.block [(qnan, snan)]) invalid := by decide +kernel

-- Check all summary bits, count and the surviving low digit, even when invalid masks the sum.
private def mixed : Plan Binary64 :=
  .join (.block [snan, inf, tiny]) (.join (.block [-tiny]) (.block [-inf, tiny]))

private theorem metadata :
    mixed.run? 4 1 ofScalar =
      some ⟨.cons 1 (.top 0), 6, ⟨true, true, true, true, true, true⟩⟩ ∧
    mixed.run? 4 1 ofScalar =
      (Plan.join (.block [tiny, -inf, snan, -tiny]) (.block [tiny, inf])).run? 4 1 ofScalar :=
  by decide +kernel

-- A quiet NaN does not short-circuit finite updates. Overflow of the state is
-- distinct from IEEE overflow on delivery. Two 2-bit words span [-8, 7].
private theorem shortBlock :
    sumWith? 2 1 rn [qnan, ⟨7#_⟩, tiny, -tiny] = none ∧
    sumWith? 2 1 rn [qnan, ⟨7#_⟩, -tiny, tiny] = some ⟨nan, {}⟩ ∧
    dotWith? 2 1 rn [(tiny, tiny)] = some ⟨pz, { underflow := true, inexact := true }⟩ :=
  by decide +kernel

end Silmaril.Numeric.Superaccumulator.Chunked.Packed
