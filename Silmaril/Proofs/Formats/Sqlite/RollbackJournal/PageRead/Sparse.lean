module

public import Silmaril.Formats.Sqlite.RollbackJournal.PageRead.Defs
import Silmaril.Formats.Sqlite.RollbackJournal.Thms
import Silmaril.Formats.Sqlite.File.View.Materialize.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.RollbackJournal.PageRead
open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.RollbackJournal

theorem read_iff {b : ByteArray} {j : Journal} (v : Valid b j) (p : Nat) (bs : List UInt8) :
    j.pageRead p = some bs ↔ ∃ rec ∈ j.records, rec.number = p ∧ rec.page.materialize.toList = bs := by
  rw [Journal.pageRead, Option.map_eq_some_iff]
  constructor
  · rintro ⟨page, hit, eq⟩
    obtain ⟨rec, mem, num, rfl⟩ := (v.page?_iff p page).mp hit
    exact ⟨rec, mem, num, eq⟩
  · rintro ⟨rec, mem, num, eq⟩
    exact ⟨rec.page, (v.page?_iff p rec.page).mpr ⟨rec, mem, num, rfl⟩, eq⟩

theorem success {b : ByteArray} {j : Journal} (v : Valid b j) {first : Segment}
    (head : j.segments.head? = some first) {p : Nat} {bs : List UInt8}
    (read : j.pageRead p = some bs) :
    0 < first.header.pageSize ∧ 0 < p ∧ p ≤ first.header.originalSize ∧
      p ≠ Locking.lockBytePage first.header.pageSize ∧ bs.length = first.header.pageSize := by
  obtain ⟨page, hp, rfl⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨f, e, lo, hi, lock, width⟩ := v.page?_bounds hp
  cases Option.some.inj (e.symm.trans head)
  have c := v.2.2
  unfold Journal.Conforms at c
  split at c
  · contradiction
  · next s _ eq =>
      simp [eq] at head
      subst s
      have ok := c.1
      simp [File.validPageSize] at ok
      exact ⟨by omega, lo, hi, lock, by simp [File.View.materialize_length, width]⟩

theorem equiv_iff {b : ByteArray} {j : Journal} (v : Valid b j) (original : Silmaril.PageRead) :
    Silmaril.PageRead.Equiv j.pageRead original ↔
      (∀ rec ∈ j.records, original rec.number = some rec.page.materialize.toList) ∧
      (∀ p, (original p).isSome → ∃ rec ∈ j.records, rec.number = p) := by
  constructor
  · intro eq
    constructor
    · intro rec mem
      rw [← eq]
      exact (read_iff v _ _).mpr ⟨rec, mem, rfl, rfl⟩
    · intro p has
      rw [← eq] at has
      obtain ⟨bs, read⟩ := Option.isSome_iff_exists.mp has
      obtain ⟨rec, mem, num, _⟩ := (read_iff v p bs).mp read
      exact ⟨rec, mem, num⟩
  · rintro ⟨agree, covers⟩ p
    cases e : j.pageRead p with
    | some bs =>
      obtain ⟨rec, mem, rfl, rfl⟩ := (read_iff v p bs).mp e
      exact (agree rec mem).symm
    | none =>
      cases h : original p with
      | none => rfl
      | some bs =>
        obtain ⟨rec, mem, num⟩ := covers p (by simp [h])
        have hit := (read_iff v p _).mpr ⟨rec, mem, num, rfl⟩
        rw [e] at hit
        cases hit

end Silmaril.Proofs.Formats.Sqlite.RollbackJournal.PageRead
