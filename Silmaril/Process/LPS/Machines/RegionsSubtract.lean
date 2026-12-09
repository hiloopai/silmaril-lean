module

public import Silmaril.Process.LPS.Machines.ProcessMemory
public import Silmaril.X86.Sys.Defs

/-!
# `regionsSubtract` and `X86.Sys.cut` agree on the region list

Two definitions remove a range from a `Process.Memory` region list, piece by piece:

* `X86.Sys.cut rs a n` (`Silmaril/X86/Sys/Defs.lean`) takes a start and a length. It gives the
  region list after `munmap`, `mremap` shrinking, `brk` shrinking and the fresh `mmap`
  mappings;
* `LPS.Machines.regionsSubtract rs lo hi` (`ProcessMemory.lean`) takes a start and an exclusive
  end. It gives the region list after LPS `unmapRange` and `zeroRange`.

They emit the same pieces in the same order for every list when the end is the start plus the
length (`cut_eq_regionsSubtract`), hence for every `lo ≤ hi` (`regionsSubtract_eq_cut`). With
`hi < lo` they can differ, since `regionsSubtract` may keep two overlapping remainders;
`regionsSubtract_reversed_ne_cut` is one concrete witness, not a claim about every input.

This is a statement about region lists only. The two unmaps stay distinct: `X86.Sys.munmap`
changes only `regions` and keeps the old bytes as unreachable backing, while
`LPS.Machines.unmapRange` also erases the bytes of the range (modulo `2^64`). Neither
definition is rewritten in terms of the other. Defining `cut` through `regionsSubtract` would
make `X86.Sys.Defs` import the LPS closure (`Process.LPS.Isa`), and would change the term that
the modules importing `X86.Sys.Defs` reduce through. Defining `regionsSubtract` through `cut`
would change its meaning for `hi < lo`. This module is a leaf that nothing imports, so neither
side gains the other's imports.
-/

@[expose] public section

namespace Silmaril.Process.LPS.Machines

open Silmaril.Process (Region)

/-- `cut` with a length is `regionsSubtract` with the end `a + n`. -/
theorem cut_eq_regionsSubtract (rs : List Region) (a n : Nat) :
    X86.Sys.cut rs a n = regionsSubtract rs a (a + n) := by
  simp only [X86.Sys.cut, regionsSubtract, Region.subtract]
  congr 1; funext ⟨b, s, p⟩
  by_cases h : b < a <;> simp [h]
  omega

/-- `regionsSubtract` with ordered bounds is `cut` with the length `hi - lo`. -/
theorem regionsSubtract_eq_cut (rs : List Region) {lo hi : Nat} (h : lo ≤ hi) :
    regionsSubtract rs lo hi = X86.Sys.cut rs lo (hi - lo) := by
  rw [cut_eq_regionsSubtract, Nat.add_sub_cancel' h]

/-! ## Fixtures -/

open X86.Sys (rw)

-- A range strictly inside a region splits it in two.
example : X86.Sys.cut [⟨0, 10, rw⟩] 3 4 = [⟨0, 3, rw⟩, ⟨7, 3, rw⟩] := by decide
example : regionsSubtract [⟨0, 10, rw⟩] 3 7 = [⟨0, 3, rw⟩, ⟨7, 3, rw⟩] := by decide

-- A range that ends at a region's base, or starts at its end, leaves it whole.
example : X86.Sys.cut [⟨4, 4, rw⟩] 0 4 = [⟨4, 4, rw⟩] := by decide
example : X86.Sys.cut [⟨4, 4, rw⟩] 8 2 = [⟨4, 4, rw⟩] := by decide
example : regionsSubtract [⟨4, 4, rw⟩] 0 4 = [⟨4, 4, rw⟩] := by decide
example : regionsSubtract [⟨4, 4, rw⟩] 8 10 = [⟨4, 4, rw⟩] := by decide

-- A covering range removes the region.
example : X86.Sys.cut [⟨4, 4, rw⟩] 2 10 = [] := by decide

-- An empty range is not the identity: it splits a region it falls inside.
example : X86.Sys.cut [⟨0, 10, rw⟩] 5 0 = [⟨0, 5, rw⟩, ⟨5, 5, rw⟩] := by decide
example : regionsSubtract [⟨0, 10, rw⟩] 5 5 = [⟨0, 5, rw⟩, ⟨5, 5, rw⟩] := by decide

-- An empty region left of the range is kept, still empty.
example : X86.Sys.cut [⟨5, 0, rw⟩] 7 1 = [⟨5, 0, rw⟩] := by decide

-- With reversed bounds `regionsSubtract` keeps two overlapping remainders, and `cut` at the
-- truncated length `hi - lo = 0` splits at `lo` instead.
example : regionsSubtract [⟨0, 10, rw⟩] 6 4 = [⟨0, 6, rw⟩, ⟨4, 6, rw⟩] := by decide
example : X86.Sys.cut [⟨0, 10, rw⟩] 6 (4 - 6) = [⟨0, 6, rw⟩, ⟨6, 4, rw⟩] := by decide

/-- The order hypothesis of `regionsSubtract_eq_cut` is needed: one witness with `hi < lo`. -/
theorem regionsSubtract_reversed_ne_cut :
    regionsSubtract [⟨0, 10, rw⟩] 6 4 ≠ X86.Sys.cut [⟨0, 10, rw⟩] 6 (4 - 6) := by
  decide

end Silmaril.Process.LPS.Machines
