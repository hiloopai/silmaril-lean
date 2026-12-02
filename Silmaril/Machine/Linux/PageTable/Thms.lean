module

public import Silmaril.Machine.Linux.PageTable.Defs
import Silmaril.Proofs.Machine.Linux.PageTable.Core

public section

namespace Silmaril.Machine.Linux.PageTable

universe u

variable {g : Geometry} {P : Nat → Type u}

theorem Hit.ranges (hit : Hit g) :
    hit.entry.2.Covers hit.virtualAddress ∧ hit.virtualAddress < g.virtualLimit ∧
      hit.entry.2.frame.base ≤ hit.physicalAddress ∧
      hit.physicalAddress < hit.entry.2.frame.base + 2 ^ hit.entry.1 ∧
      hit.physicalAddress < g.physicalLimit :=
  Proofs.Machine.Linux.PageTable.hit_ranges hit

/-- Translation preserves the byte offset within the two page intervals. -/
theorem Hit.offset_preserved (hit : Hit g) :
    hit.virtualAddress - hit.entry.2.virtualBase = hit.offset.val ∧
      hit.physicalAddress - hit.entry.2.frame.base = hit.offset.val :=
  ⟨Nat.add_sub_cancel_left .., Nat.add_sub_cancel_left ..⟩

theorem Table.matches_unique {table : Table g} {address : Nat} {a b : Hit g}
    (ha : table.Matches address a) (hb : table.Matches address b) : a = b :=
  Proofs.Machine.Linux.PageTable.matches_unique ha hb

theorem Table.lookup_eq_some_iff {table : Table g} {address : Nat} {hit : Hit g} :
    table.lookup address = some hit ↔ table.Matches address hit :=
  Proofs.Machine.Linux.PageTable.lookup_eq_some_iff

theorem Table.lookup_eq_none_iff (table : Table g) (address : Nat) :
    table.lookup address = none ↔ ∀ entry ∈ table.entries, ¬ entry.2.Covers address :=
  Proofs.Machine.Linux.PageTable.lookup_eq_none_iff table address

theorem Table.translate_eq_some_iff {table : Table g} {address physical : Nat} :
    table.translate address = some physical ↔
      ∃ hit, table.Matches address hit ∧ hit.physicalAddress = physical :=
  Proofs.Machine.Linux.PageTable.translate_eq_some_iff

theorem Table.resolve_eq_some_iff {table : Table g} {memory : Memory P} {address : Nat}
    {hit : Hit g} {page : P hit.entry.1} :
    table.resolve memory address = some ⟨hit, page⟩ ↔
      table.Matches address hit ∧ memory hit.entry.1 hit.entry.2.frame = some page :=
  Proofs.Machine.Linux.PageTable.resolve_eq_some_iff

theorem Table.readByte_eq_some_iff {table : Table g} {memory : Memory P}
    {get : ∀ shift, P shift → Fin (2 ^ shift) → UInt8} {address : Nat} {byte : UInt8} :
    table.readByte memory get address = some byte ↔
      ∃ (hit : Hit g) (page : P hit.entry.1), table.Matches address hit ∧
        memory hit.entry.1 hit.entry.2.frame = some page ∧ get hit.entry.1 page hit.offset = byte :=
  Proofs.Machine.Linux.PageTable.readByte_eq_some_iff

/-- A read fails if the address is unmapped or its frame is missing. -/
theorem Table.readByte_eq_none_iff {table : Table g} {memory : Memory P}
    {get : ∀ shift, P shift → Fin (2 ^ shift) → UInt8} {address : Nat} :
    table.readByte memory get address = none ↔
      ∀ hit, table.Matches address hit → memory hit.entry.1 hit.entry.2.frame = none :=
  Proofs.Machine.Linux.PageTable.readByte_eq_none_iff

theorem Table.byteAt_of_readByte {table : Table g} {memory : Memory P}
    {get : ∀ shift, P shift → Fin (2 ^ shift) → UInt8} {address physical : Nat} {byte : UInt8}
    (translation : table.translate address = some physical)
    (read : table.readByte memory get address = some byte) : memory.ByteAt get physical byte :=
  Proofs.Machine.Linux.PageTable.byteAt_of_readByte translation read

/-- Successful reads through aliases agree when the physical byte views are coherent. -/
theorem Memory.readByte_eq_of_alias {other : Geometry} {left : Table g} {right : Table other}
    {memory : Memory P} {get : ∀ shift, P shift → Fin (2 ^ shift) → UInt8}
    {a b physical : Nat} {x y : UInt8} (coherent : memory.ByteCoherent get)
    (leftTranslation : left.translate a = some physical)
    (rightTranslation : right.translate b = some physical)
    (leftRead : left.readByte memory get a = some x) (rightRead : right.readByte memory get b = some y) :
    x = y :=
  coherent physical x y (Table.byteAt_of_readByte leftTranslation leftRead)
    (Table.byteAt_of_readByte rightTranslation rightRead)

end Silmaril.Machine.Linux.PageTable
