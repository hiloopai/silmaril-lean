module

import Silmaril.Machine.Linux.PageTable.Thms
import Init.Data.List.Pairwise

namespace Silmaril.Machine.Linux.PageTable

-- A lower-half x86-64-style profile with 4 KiB, 2 MiB and 1 GiB mappings.
private def geometry : Geometry := ⟨2 ^ 47, 2 ^ 52, [12, 21, 30]⟩

private def baseMapping : Mapping geometry 12 :=
  ⟨0x1000, ⟨0x401000, rfl⟩, by decide, rfl, by decide, by decide⟩

private def aliasMapping : Mapping geometry 12 :=
  { baseMapping with virtualBase := 0x3000, virtualAligned := rfl, virtualBound := by decide }

private def largeMapping : Mapping geometry 21 :=
  ⟨0x200000, ⟨0x400000, rfl⟩, by decide, rfl, by decide, by decide⟩

private def unbackedMapping : Mapping geometry 12 :=
  ⟨0x400000, ⟨0x700000, rfl⟩, by decide, rfl, by decide, by decide⟩

private def table : Table geometry where
  entries := [⟨12, baseMapping⟩, ⟨12, aliasMapping⟩, ⟨21, largeMapping⟩, ⟨12, unbackedMapping⟩]
  disjoint := by
    simp [List.pairwise_cons, Entry.Disjoint, baseMapping, aliasMapping, largeMapping,
      unbackedMapping]

private def memory : Memory (fun shift => Fin (2 ^ shift) → UInt8) :=
  fun shift frame =>
    if (shift = 12 ∧ frame.base = 0x401000) ∨ (shift = 21 ∧ frame.base = 0x400000)
    then some fun offset => UInt8.ofNat (frame.base + offset.val)
    else none

private def getByte (shift : Nat) (page : Fin (2 ^ shift) → UInt8) (offset : Fin (2 ^ shift)) :
    UInt8 := page offset

private theorem coherent : memory.ByteCoherent getByte := by
  have claim : ∀ address byte, memory.ByteAt getByte address byte → UInt8.ofNat address = byte := by
    rintro address byte ⟨shift, frame, page, offset, backing, addressEq, value⟩
    unfold memory at backing
    split at backing
    · cases Option.some.inj backing
      rw [← addressEq, ← value]
      rfl
    · contradiction
  intro address a b ha hb
  exact (claim address a ha).symm.trans (claim address b hb)

example : table.lookup 0x1fff = some ⟨⟨12, baseMapping⟩, ⟨0xfff, by decide⟩⟩ := rfl
example : table.readByte memory getByte 0x1fff = some 0xff := rfl

example : table.lookup 0x3fffff = some ⟨⟨21, largeMapping⟩, ⟨0x1fffff, by decide⟩⟩ := rfl
example : table.translate 0x3fffff = some 0x5fffff := rfl
example : table.readByte memory getByte 0x3fffff = some 0xff := rfl

-- The base-page aliases share a typed frame. The large mapping also reaches that byte.
example : table.translate 0x307b = some 0x40107b := rfl
example : table.readByte memory getByte 0x307b = some 0x7b := rfl
example : table.translate 0x20107b = some 0x40107b := rfl
example : table.readByte memory getByte 0x20107b = some 0x7b := rfl
example {a b : UInt8} (ha : table.readByte memory getByte 0x107b = some a)
    (hb : table.readByte memory getByte 0x20107b = some b) : a = b :=
  Memory.readByte_eq_of_alias (physical := 0x40107b) coherent rfl rfl ha hb

-- End of the base page, the exclusive address limit, and missing backing.
example : table.lookup 0x2000 = none := rfl
example : table.readByte memory getByte 0x2000 = none := rfl
example : table.lookup geometry.virtualLimit = none := rfl
example : table.translate 0x400000 = some 0x700000 := rfl
example : table.resolve memory 0x400000 = none := rfl
example : table.readByte memory getByte 0x400000 = none := rfl

-- A 4 KiB subinterval of the 2 MiB virtual range cannot coexist with that mapping.
example (small : Mapping geometry 12) (start : small.virtualBase = 0x201000) :
    ¬ Entry.Disjoint ⟨21, largeMapping⟩ ⟨12, small⟩ := by
  simp [Entry.Disjoint, largeMapping, start]

end Silmaril.Machine.Linux.PageTable
