module

public import Silmaril.Formats.Linux.Pagemap.KPage.Defs
import Silmaril.Proofs.Formats.Linux.Pagemap.KPage.Codec

public section

namespace Silmaril.Formats.Linux.Pagemap

@[simp] theorem KPageFlag.ofBit?_bit (flag : KPageFlag) : ofBit? flag.bit.val = some flag :=
  Proofs.Formats.Linux.Pagemap.KPage.flag_lookup_bit flag

theorem KPageFlag.ofBit?_eq_some_iff (index : Nat) (flag : KPageFlag) :
    ofBit? index = some flag ↔ index = flag.bit.val :=
  Proofs.Formats.Linux.Pagemap.KPage.flag_lookup_eq_some_iff index flag

theorem KPageFlag.ofBit?_eq_none_iff (index : Nat) : ofBit? index = none ↔ 27 ≤ index :=
  List.getElem?_eq_none_iff

theorem KPageFlags.get_decode (word : UInt64) (flag : KPageFlag) :
    (decode word).get flag = word.toBitVec.getLsbD flag.bit.val :=
  Proofs.Formats.Linux.Pagemap.KPage.flags_get_decode word flag

theorem KPageFlags.get_encode (flags : KPageFlags) (flag : KPageFlag) :
    flags.encode.toBitVec.getLsbD flag.bit.val = flags.get flag :=
  Proofs.Formats.Linux.Pagemap.KPage.flags_get_encode flags flag

@[simp] theorem KPageFlags.decode_encode (flags : KPageFlags) : decode flags.encode = flags :=
  Proofs.Formats.Linux.Pagemap.KPage.flags_decode_encode flags

@[simp] theorem KPageFlags.encode_decode (word : UInt64) : (decode word).encode = word :=
  Proofs.Formats.Linux.Pagemap.KPage.flags_encode_decode word

@[simp] theorem KPageCount.decode_encode (record : KPageCount) : decode record.encode = record :=
  rfl

@[simp] theorem KPageCount.encode_decode (word : UInt64) : (decode word).encode = word :=
  rfl

theorem KPageCount.LargeFolioMapcounts.reportedAverage_eq_zero_iff (counts : LargeFolioMapcounts) :
    counts.reportedAverage = 0 ↔ counts.entireMappings = 0 ∧ counts.partialMappings = 0 := by
  by_cases h : counts.partialMappings = 0 <;> simp [reportedAverage, h, Nat.max_eq_zero_iff]

theorem KPageCount.LargeFolioMapcounts.one_le_reportedAverage (counts : LargeFolioMapcounts)
    (mapped : counts.AnyMapped) : 1 ≤ counts.reportedAverage := by
  refine Nat.one_le_iff_ne_zero.mpr fun zero => ?_
  obtain ⟨entireZero, partialZero⟩ := (reportedAverage_eq_zero_iff counts).mp zero
  exact mapped.elim (by simp [entireZero]) (by simp [partialZero])

/-- When the large folio has a tracked mapping, the averaged word is at least one. -/
theorem KPageCount.one_le_of_averageFor {record : KPageCount} {counts : LargeFolioMapcounts}
    (average : record.AverageFor counts) (mapped : counts.AnyMapped) : 1 ≤ record.count.toNat := by
  rw [show record.count.toNat = counts.reportedAverage from average]
  exact counts.one_le_reportedAverage mapped

@[simp] theorem KPageCgroup.decode_encode (record : KPageCgroup) : decode record.encode = record :=
  rfl

@[simp] theorem KPageCgroup.encode_decode (word : UInt64) : (decode word).encode = word :=
  rfl

@[simp] theorem KPageCgroup.reportedInode?_eq_none_iff (record : KPageCgroup) :
    record.reportedInode? = none ↔ record.inode = 0 := by
  by_cases zero : record.inode = 0 <;> simp [reportedInode?, zero]

end Silmaril.Formats.Linux.Pagemap
