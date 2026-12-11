module

import Silmaril.Machine.VirtualAddress.Thms

/-! # Kernel evaluations at the boundaries of the canonical halves -/

open Silmaril.Machine.VirtualAddress

-- Last low word, first hole word, last hole word, first high word.
example : (Virt48.ofUInt64? 0x00007fffffffffff).isSome := by decide +kernel
example : Virt48.ofUInt64? 0x0000800000000000 = none := by decide +kernel
example : Virt48.ofUInt64? 0xffff7fffffffffff = none := by decide +kernel
example : (Virt48.ofUInt64? 0xffff800000000000).isSome := by decide +kernel

example : (Virt57.ofUInt64? 0x00ffffffffffffff).isSome := by decide +kernel
example : Virt57.ofUInt64? 0x0100000000000000 = none := by decide +kernel
example : Virt57.ofUInt64? 0xfeffffffffffffff = none := by decide +kernel
example : (Virt57.ofUInt64? 0xff00000000000000).isSome := by decide +kernel

-- Adjacent halves at width 64.
example : (Virt64.ofUInt64 0x7fffffffffffffff).split.isLeft := by decide +kernel
example : (Virt64.ofUInt64 0x8000000000000000).split.isRight := by decide +kernel

example : (Virt48.ofUInt64? 0).isSome := by decide +kernel
example : (Virt48.ofUInt64? (-1)).isSome := by decide +kernel
example : (Address.ofUInt64? 0 : Option Low48Interior) = none := by decide +kernel
example : (Address.ofUInt64? (-1) : Option High57Interior) = none := by decide +kernel
example : (Address.ofUInt64? (-2) : Option Virt48Interior).isSome := by decide +kernel

private def high : Virt48 := ⟨0xffff800000000001, by decide, by decide⟩

example : ((high : Virt64) : UInt64) = 0xffff800000000001 := by decide +kernel
example : Virt48.ofUInt64? high.toVirt57.toVirt64.raw = some high := by decide +kernel
example : high.split.isRight ∧ Address.join high.split = high := by decide +kernel
