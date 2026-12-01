module

import Silmaril.Formats.Linux.Pagemap.KPage

namespace Silmaril.Formats.Linux.Pagemap

example : KPageFlag.ofBit? 26 = some .pageTable ∧ KPageFlag.ofBit? 27 = none := by decide

-- This word sets PGTABLE as well as opaque bits 27, 32 and 63.
example : KPageFlags.decode 0x800000010c000000 =
    { pageTable := true, unknownHighBits := 0x1000000021 } := by decide

example : ({ pageTable := true, unknownHighBits := 0x1000000021 } : KPageFlags).encode =
    0x800000010c000000 := by decide

-- These observations can carry both fields at once.
example : KPageFlags.decode 0x01400000 = { thp := true, zeroPage := true } := by decide

example : KPageFlags.decode 0x00010080 = { slab := true, compoundTail := true } := by decide

example : (KPageFlags.decode 0x00100000).noPage = true ∧
    (KPageFlags.decode 0).noPage = false := by decide

private def sparseFolio : KPageCount.LargeFolioMapcounts := ⟨3, by decide, 0, 1⟩

-- An eight-page folio with one partial mapping still yields one at every PFN. An unmapped
-- constituent's exact count would be zero.
example : (KPageCount.decode 1).AverageFor sparseFolio ∧
    ¬ (KPageCount.decode 1).ExactFor 0 := ⟨rfl, by simp [KPageCount.ExactFor, KPageCount.decode]⟩

example : (KPageCount.decode 0).ExactFor 0 ∧
    (KPageCount.decode 0).AverageFor ⟨3, by decide, 0, 0⟩ := ⟨rfl, rfl⟩

-- Six partial entries across four pages round to two, added to two entire mappings.
example : (KPageCount.decode 4).AverageFor ⟨2, by decide, 2, 6⟩ := rfl

example : (KPageCount.decode 0xffffffffffffffff).count.toNat = 2 ^ 64 - 1 := by decide

example : (some (KPageCgroup.decode 0) : Option KPageCgroup) ≠ none := by decide

example : (KPageCgroup.decode 0).reportedInode? = none ∧
    (KPageCgroup.decode 0xffffffffffffffff).reportedInode? = some 0xffffffffffffffff := by decide

end Silmaril.Formats.Linux.Pagemap
