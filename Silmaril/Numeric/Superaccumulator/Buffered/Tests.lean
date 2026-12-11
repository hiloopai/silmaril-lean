module

import Silmaril.Numeric.Superaccumulator.Buffered.Defs
meta import Silmaril.Numeric.Superaccumulator.Buffered.Defs

/-! # Wrapped batches, transfers and IEEE delivery -/

namespace Silmaril.Numeric.Superaccumulator.Buffered

open Ieee754

private def rn := RoundingMode.nearestTiesToEven
private def one : Binary64 := ⟨0x3ff0000000000000#_⟩
private def belowTwo : Binary64 := ⟨0x3fffffffffffffff#_⟩
private def tiny : Binary64 := ⟨1#_⟩
private def top : Binary64 := ⟨0x7fefffffffffffff#_⟩
private def pz : Binary64 := ⟨0#_⟩
private def inf : Binary64 := ⟨0x7ff0000000000000#_⟩
private def nan : Binary64 := ⟨0x7ff8000000000000#_⟩

-- Two negative inputs wrap. The raw word still contains metadata.
private def x : Binary64 := ⟨0xbff0000000000001#_⟩
private def pair := (({} : Batch).push x).push x

example : pair.word = 0x7fe0000000000002#64 ∧ pair.fractions (key x) = 2 ∧
    pair.coefficient (key x) = 2 ^ 53 + 2 := by decide +kernel

-- All 4096 fractions maximal. Reinstating the hidden bits needs a 65th bit.
private def full : Batch := ⟨0xfffffffffffff000#64, 4096⟩

example : full.Rep 1023 (2 ^ 64 - 4096) := by unfold Batch.Rep; decide +kernel
example : full.coefficient 1023 = 2 ^ 65 - 4096 ∧
    full.coefficient 0 = 2 ^ 64 - 4096 := by decide +kernel
example : full.limbs 1023 31 = ⟨0, 2 ^ 32 - 2048, 2 ^ 32 - 1⟩ := by decide +kernel

-- Execute the actual stream across the rollover. The other key stays pending.
#guard
  let a := collect (tiny :: List.replicate 4096 belowTwo)
  let b := a.add one
  decide (a.bins[1023]? = some full ∧ a.committed = 0 ∧
    b.bins[1023]? = some (({} : Batch).push one) ∧ b.bins[0]? = a.bins[0]? ∧
    b.committed = 4096 * scalarTerm belowTwo ∧
    b.drain.total = b.committed + scalarTerm one + 1 ∧ b.count = 4098)

-- Subnormals and the first normal binade share a shift but occupy different keys.
private def boundary := collect [⟨0x000fffffffffffff#_⟩, tiny, ⟨0x8010000000000000#_⟩]
example : boundary.bins.size = 2 ∧ (boundary.flush 0).committed = 2 ^ 52 ∧
    (boundary.flush 0).drain.finish .towardNegative = ⟨-pz, {}⟩ := by decide +kernel

private def left := (collect [top, tiny, top]).flush (key top)
private def right := collect [-top, -top]

example : (left.merge right).drain.finish rn = ⟨tiny, {}⟩ := by decide +kernel

example : sumWith rn [top, top] = ⟨inf, { overflow := true, inexact := true }⟩ ∧
    sumWith rn [one, ⟨0x3ca0000000000000#_⟩] = ⟨one, { inexact := true }⟩ :=
  by decide +kernel

example : sumWith .towardNegative [] = ⟨pz, {}⟩ ∧
    sumWith rn [-pz, -pz] = ⟨-pz, {}⟩ ∧ sumWith rn [pz, -pz] = ⟨pz, {}⟩ :=
  by decide +kernel

example : (collect [inf, -inf, nan]).bins.size = 0 ∧
    sumWith rn [inf, -inf, nan] = ⟨nan, { invalidOperation := true }⟩ ∧
    sumWith rn [⟨0x7ff0000000000001#_⟩] = ⟨nan, { invalidOperation := true }⟩ ∧
    sumWith rn [-nan, inf] = ⟨nan, {}⟩ ∧ sumWith rn [tiny, -inf] = ⟨-inf, {}⟩ :=
  by decide +kernel

end Silmaril.Numeric.Superaccumulator.Buffered
