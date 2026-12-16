module

import Silmaril.SSA.Analysis.Memory.Thms

/-! Boundary cases for SimpleProfiles on Neel Krishnaswami's typed SSA. -/

open Silmaril.SSA.Analysis Silmaril.SSA.Analysis.Memory Silmaril.SSA.SimpleProfiles

private def g : Grants := ⟨[⟨0, 2^64⟩], [⟨16, 16⟩]⟩

private def probe (xs ys : Values (BitVec 64)) :=
  alias g (.load .i64 0) (.store .i32 0) xs ys

-- Adjacent windows. Distinct base addresses alone would miss partial overlap.
example : probe (.known [8]) (.known [16]) = .noAlias := by decide +kernel
example : probe (.known [8, 9]) (.known [16]) = .mayAlias := by decide +kernel
example : probe (.known [16]) (.known [16]) = .mayAlias := by decide +kernel

-- Unknown, impossible, null, overflowing and insufficiently granted accesses.
example : probe .unknown (.known [16]) = .mayAlias := by decide +kernel
example : probe (.known [8]) (.known []) = .mayAlias := by decide +kernel
example : probe (.known [0]) (.known [16]) = .mayAlias := by decide +kernel
example : probe (.known [0xffffffffffffffff]) (.known [16]) = .mayAlias := by decide +kernel
example : probe (.known [8]) (.known [30]) = .mayAlias := by decide +kernel
