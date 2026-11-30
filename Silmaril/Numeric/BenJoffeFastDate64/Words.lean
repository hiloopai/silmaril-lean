/-
Copyright (c) 2025 Ben Joffe
SPDX-License-Identifier: BSL-1.0
-/
module

public import Silmaril.Numeric.BenJoffeFastDate64.Defs
public import Init.Data.BitVec.Lemmas

/-! # Fixed-width transcription of the wide decoder

The input and returned year use signed two's-complement interpretation. The
other operations use unsigned words. The multiply operands are zero-extended,
as in [the pinned C++ 128-bit helper]
(https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/_portable_uint128.hpp#L13-L22).
The word model has defined wrap at every width. The correctness theorems give
the guard under which the source's signed year addition is representable.
-/

@[expose] public section

namespace Silmaril.Numeric.BenJoffeFastDate64

open Gregorian (CivilDate)

def mulWide64 (a b : BitVec 64) : BitVec 128 := a.setWidth 128 * b.setWidth 128

def high64 (word : BitVec 128) : BitVec 64 := (word >>> (64 : Nat)).setWidth 64

def finishWord (profile : Profile) (year : BitVec 64) (part : BitVec 32) : CivilDate :=
  let bumpOther := part < BitVec.ofInt 32 (3952 * profile.scale)
  let phase := if profile = .other ∧ bumpOther
    then BitVec.ofInt 32 (5980 * profile.scale) else BitVec.ofInt 32 (30556 * profile.scale)
  let n := ((year % 4) * BitVec.ofInt 64 (16 * profile.scale) +
    phase.setWidth 64 - part.setWidth 64).setWidth 32
  let width := BitVec.ofInt 32 (2048 * profile.scale)
  let m := n / width
  let d := (high64 (mulWide64 (BitVec.ofInt 64 (dayMultiplier profile))
    ((n % width).setWidth 64))).setWidth 32
  let bump := if profile = .arm then 12 < m else bumpOther
  let month := if profile = .arm ∧ bump then m - 12 else m
  ⟨(year + (if bump then 1 else 0)).toInt, month.toNat, (d + 1).toNat⟩

/-- The wide range-test decoder with each C++ arithmetic width explicit. -/
def decodeWord (profile : Profile) (day : BitVec 64) : CivilDate :=
  let rev := BitVec.ofInt 64 dayShift - day
  let cen := high64 (mulWide64 (BitVec.ofInt 64 centuryMultiplier) rev)
  let jul := rev - cen / 4 + cen
  let num := mulWide64 (BitVec.ofInt 64 yearMultiplier) jul
  let year := (BitVec.ofInt 128 yearShift - (num >>> (64 : Nat))).setWidth 64
  let low := num.setWidth 64
  let part := (high64 (mulWide64 (BitVec.ofInt 64 (24451 * profile.scale)) low)).setWidth 32
  finishWord profile year part

end Silmaril.Numeric.BenJoffeFastDate64
