module

public import Silmaril.Machine.Linux.PageTable.Defs
public import Init.Data.List.Pairwise

public section

namespace Silmaril.Proofs.Machine.Linux.PageTable

open Silmaril.Machine.Linux.PageTable

universe u

variable {g : Geometry} {P : Nat → Type u}

theorem hit_ranges (hit : Hit g) :
    hit.entry.2.Covers hit.virtualAddress ∧ hit.virtualAddress < g.virtualLimit ∧
      hit.entry.2.frame.base ≤ hit.physicalAddress ∧
      hit.physicalAddress < hit.entry.2.frame.base + 2 ^ hit.entry.1 ∧
      hit.physicalAddress < g.physicalLimit := by
  have offset := hit.offset.isLt
  have virtual := hit.entry.2.virtualBound
  have physical := hit.entry.2.physicalBound
  unfold Hit.virtualAddress Hit.physicalAddress
  omega

private theorem Entry.disjoint_excludes {a b : Entry g} {address : Nat}
    (disjoint : a.Disjoint b) (ha : a.2.Covers address) (hb : b.2.Covers address) : False := by
  rcases ha with ⟨haStart, haEnd⟩
  rcases hb with ⟨hbStart, hbEnd⟩
  cases disjoint <;> omega

private theorem entry_unique {entries : List (Entry g)} (disjoint : entries.Pairwise Entry.Disjoint)
    {a b : Entry g} {address : Nat} (ma : a ∈ entries) (mb : b ∈ entries)
    (ha : a.2.Covers address) (hb : b.2.Covers address) : a = b := by
  induction disjoint with
  | nil => simp at ma
  | cons headDisjoint _ ih =>
    rcases List.mem_cons.mp ma with rfl | maTail
    · rcases List.mem_cons.mp mb with rfl | mbTail
      · rfl
      · exact (Entry.disjoint_excludes (headDisjoint b mbTail) ha hb).elim
    · rcases List.mem_cons.mp mb with rfl | mbTail
      · exact (Entry.disjoint_excludes (headDisjoint a maTail) hb ha).elim
      · exact ih maTail mbTail

theorem matches_unique {table : Table g} {address : Nat} {a b : Hit g}
    (ma : table.Matches address a) (mb : table.Matches address b) : a = b := by
  rcases ma with ⟨ma, ha⟩
  rcases mb with ⟨mb, hb⟩
  have he := entry_unique table.disjoint ma mb
    (ha ▸ (hit_ranges a).1) (hb ▸ (hit_ranges b).1)
  obtain ⟨a, ao⟩ := a
  obtain ⟨b, bo⟩ := b
  change a = b at he
  subst b
  have ho : ao = bo := Fin.ext (by
    change a.2.virtualBase + ao.val = address at ha
    change a.2.virtualBase + bo.val = address at hb
    omega)
  subst bo
  rfl

private theorem entry_lookup_eq_none_iff (entry : Entry g) (address : Nat) :
    entry.lookup address = none ↔ ¬ entry.2.Covers address := by
  by_cases h : entry.2.Covers address <;> simp [Entry.lookup, h]

theorem lookup_eq_none_iff (table : Table g) (address : Nat) :
    table.lookup address = none ↔ ∀ entry ∈ table.entries, ¬ entry.2.Covers address := by
  simp only [Table.lookup, List.findSome?_eq_none_iff, entry_lookup_eq_none_iff]

private theorem lookup_sound {table : Table g} {address : Nat} {hit : Hit g}
    (found : table.lookup address = some hit) : table.Matches address hit := by
  obtain ⟨entry, member, eq⟩ := List.exists_of_findSome?_eq_some found
  by_cases h : entry.2.Covers address
  · rw [Entry.lookup, dite_eq_left h] at eq
    cases eq
    exact ⟨member, Nat.add_sub_of_le h.1⟩
  · simp [Entry.lookup, h] at eq

theorem lookup_eq_some_iff {table : Table g} {address : Nat} {hit : Hit g} :
    table.lookup address = some hit ↔ table.Matches address hit := by
  refine ⟨lookup_sound, fun spec => ?_⟩
  cases found : table.lookup address with
  | none =>
    exact ((lookup_eq_none_iff table address).mp found hit.entry spec.1
      (spec.2 ▸ (hit_ranges hit).1)).elim
  | some other => rw [matches_unique (lookup_sound found) spec]

theorem translate_eq_some_iff {table : Table g} {address physical : Nat} :
    table.translate address = some physical ↔
      ∃ hit, table.Matches address hit ∧ hit.physicalAddress = physical := by
  simp only [Table.translate, Option.map_eq_some_iff, lookup_eq_some_iff]

theorem resolve_eq_some_iff {table : Table g} {memory : Memory P} {address : Nat}
    {hit : Hit g} {page : P hit.entry.1} :
    table.resolve memory address = some ⟨hit, page⟩ ↔
      table.Matches address hit ∧ memory hit.entry.1 hit.entry.2.frame = some page := by
  rw [← lookup_eq_some_iff]
  cases found : table.lookup address with
  | none => simp [Table.resolve, found]
  | some other =>
    rw [Table.resolve, found, Option.map_eq_some_iff]
    constructor
    · rintro ⟨payload, backing, h⟩
      cases h
      exact ⟨rfl, backing⟩
    · rintro ⟨h, backing⟩
      cases Option.some.inj h
      exact ⟨page, backing, rfl⟩

theorem readByte_eq_some_iff {table : Table g} {memory : Memory P}
    {get : ∀ shift, P shift → Fin (2 ^ shift) → UInt8} {address : Nat} {byte : UInt8} :
    table.readByte memory get address = some byte ↔
      ∃ (hit : Hit g) (page : P hit.entry.1), table.Matches address hit ∧
        memory hit.entry.1 hit.entry.2.frame = some page ∧ get hit.entry.1 page hit.offset = byte := by
  rw [Table.readByte, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨hit, page⟩, resolved, value⟩
    obtain ⟨spec, backing⟩ := resolve_eq_some_iff.mp resolved
    exact ⟨hit, page, spec, backing, value⟩
  · rintro ⟨hit, page, spec, backing, value⟩
    exact ⟨⟨hit, page⟩, resolve_eq_some_iff.mpr ⟨spec, backing⟩, value⟩

theorem readByte_eq_none_iff {table : Table g} {memory : Memory P}
    {get : ∀ shift, P shift → Fin (2 ^ shift) → UInt8} {address : Nat} :
    table.readByte memory get address = none ↔
      ∀ hit, table.Matches address hit → memory hit.entry.1 hit.entry.2.frame = none := by
  constructor
  · intro missing hit spec
    cases backing : memory hit.entry.1 hit.entry.2.frame with
    | none => rfl
    | some page =>
      have found := (readByte_eq_some_iff (get := get)).mpr ⟨hit, page, spec, backing, rfl⟩
      rw [missing] at found
      contradiction
  · intro absent
    cases read : table.readByte memory get address with
    | none => rfl
    | some byte =>
      obtain ⟨hit, page, spec, backing, _⟩ := readByte_eq_some_iff.mp read
      rw [absent hit spec] at backing
      contradiction

theorem byteAt_of_readByte {table : Table g} {memory : Memory P}
    {get : ∀ shift, P shift → Fin (2 ^ shift) → UInt8} {address physical : Nat} {byte : UInt8}
    (translation : table.translate address = some physical)
    (read : table.readByte memory get address = some byte) : memory.ByteAt get physical byte := by
  obtain ⟨translationHit, ht, hp⟩ := translate_eq_some_iff.mp translation
  obtain ⟨hit, page, hr, backing, value⟩ := readByte_eq_some_iff.mp read
  refine ⟨hit.entry.1, hit.entry.2.frame, page, hit.offset, backing, ?_, value⟩
  change hit.physicalAddress = physical
  rw [matches_unique hr ht, hp]

end Silmaril.Proofs.Machine.Linux.PageTable
