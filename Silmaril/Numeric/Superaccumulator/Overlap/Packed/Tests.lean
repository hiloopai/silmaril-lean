module

import Silmaril.Numeric.Superaccumulator.Overlap.Packed.Thms

/-! # Kernel checks of packed reductions, exceptional summaries and single rounding -/

namespace Silmaril.Numeric.Superaccumulator.Overlap.Packed

open Ieee754

private def rn := RoundingMode.nearestTiesToEven
private def tiny : Binary64 := ⟨1#_⟩
private def top : Binary64 := ⟨0x7fefffffffffffff#_⟩
private def inf : Binary64 := ⟨0x7ff0000000000000#_⟩
private def nz : Binary64 := ⟨0x8000000000000000#_⟩
private def bad : Result Binary64 := ⟨⟨0x7ff8000000000000#_⟩, { invalidOperation := true }⟩

example : sumWith? rn [] = some ⟨⟨0#_⟩, {}⟩ := by decide +kernel
example : sumWith? rn [nz, nz] = some ⟨nz, {}⟩ := by decide +kernel
example : sumWith? .towardNegative [tiny, -tiny] = some ⟨nz, {}⟩ := by decide +kernel
example : sumWith? rn [⟨0x000fffffffffffff#_⟩, tiny] =
    some ⟨⟨0x0010000000000000#_⟩, {}⟩ := by decide +kernel
example : sumWith? rn [⟨0x3ff0000000000000#_⟩, ⟨0x3ca0000000000000#_⟩] =
    some ⟨⟨0x3ff0000000000000#_⟩, { inexact := true }⟩ := by decide +kernel
example : sumWith? rn [top, top] = some ⟨inf, { overflow := true, inexact := true }⟩ :=
  by decide +kernel

private def cancellation : Tree :=
  .join (.batch [top, top]) (.join (.batch [-tiny]) (.batch [-top, -top]))

example : cancellation.run?.map (fun a => a.read.finish rn) = some ⟨-tiny, {}⟩ :=
  by decide +kernel
example : sumWith? rn [inf, -inf] = some bad := by decide +kernel
example : sumWith? rn [⟨0x7ff0000000000001#_⟩, ⟨0x7ff8000000000000#_⟩] = some bad :=
  by decide +kernel

end Silmaril.Numeric.Superaccumulator.Overlap.Packed
