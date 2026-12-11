module

public import Silmaril.Formats.Sqlite.RollbackJournal.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.RollbackJournal
open Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.RollbackJournal

private theorem mapM_order {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (e : xs.mapM f = some ys) : ys.map some = xs.map f := by
  induction xs generalizing ys with
  | nil => simp at e; simp [← e]
  | cons x xs ih =>
    simp [List.mapM_cons, Option.bind_eq_some_iff] at e
    obtain ⟨y, he, rest, hr, rfl⟩ := e
    simp [he, ih rest hr]

theorem segment_order {r : Raw} {stop off : Nat} {s : Segment}
    (read : r.segment? stop off = some s) :
    let start := off + s.header.sector
    let n := s.header.recordCount (r.source.size - start)
    s.offset = off ∧ r.header? off = some s.header ∧ s.records.length = n ∧
      s.dataEnd ≤ stop ∧ stop ≤ r.source.size ∧
      s.records.map some = (List.range n).map
        (fun i => r.record? s.header.pageSize (start + i * s.header.recordSize)) := by
  simp [Raw.segment?, Option.bind_eq_some_iff, guard] at read
  obtain ⟨h, hh, bounds, rs, arr, rfl⟩ := read
  have order := mapM_order _ _ _ arr
  have len := congrArg List.length order
  simp only [List.length_map, List.length_range] at len
  exact ⟨rfl, hh, len, by simpa [Segment.dataEnd, len] using bounds.2.1, bounds.2.2, order⟩

private theorem sound (r : Raw) (stop off : Nat) (ss : List Segment)
    (read : r.segments? stop off = some ss) : Layout r stop off ss := by
  fun_induction Raw.segments? r stop off generalizing ss
  · cases read
  · cases Option.some.inj read
    exact .last (by assumption) (by assumption)
  · next s e cont step ih =>
      obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp read
      exact .more e (by simpa using cont) step (ih _ hr)
  · cases read

private theorem complete {r : Raw} {stop off : Nat} {ss : List Segment}
    (layout : Layout r stop off ss) : r.segments? stop off = some ss := by
  induction layout with
  | last e done => rw [Raw.segments?, e]; simp [done]
  | more e cont step _ ih => rw [Raw.segments?, e]; simp [cont, step, ih]

theorem segments_iff (r : Raw) (stop off : Nat) (ss : List Segment) :
    r.segments? stop off = some ss ↔ Layout r stop off ss :=
  ⟨sound r stop off ss, complete⟩

theorem recognize_iff (maxBytes : Nat) (b : ByteArray) (j : Journal) :
    recognize? maxBytes b = some j ↔ b.size ≤ maxBytes ∧ Valid b j := by
  by_cases budget : b.size > maxBytes
  · simp [recognize?, budget, show ¬ b.size ≤ maxBytes by omega]
  simp only [recognize?, budget, ↓reduceIte, show b.size ≤ maxBytes by omega, true_and,
    Option.filter_eq_some_iff, decide_eq_true_eq, Option.map_eq_some_iff, segments_iff, Valid]
  constructor
  · rintro ⟨⟨ss, layout, rfl⟩, ok⟩
    exact ⟨rfl, layout, ok⟩
  · rintro ⟨ptr, layout, ok⟩
    rw [ptr]
    exact ⟨⟨_, layout, rfl⟩, ok⟩

theorem sample_iff {size : Nat} (ok : File.validPageSize size) (i : Nat) (pos : 0 < i) :
    i ≤ (size - 1) / 200 ↔ 200 * i ≤ size := by
  simp [File.validPageSize] at ok
  omega

theorem record_fields {r : Raw} {size off : Nat} {rec : Record}
    (read : r.record? size off = some rec) :
    let v := File.View.ofByteArray r.source
    v.be? off 4 = some rec.number ∧
      rec.page.source.data = r.source ∧ rec.page.start = off + 4 ∧ rec.page.length = size ∧
      (v.be? (off + 4 + size) 4).map Nat.toUInt32 = some rec.stored := by
  simp [Raw.record?, Option.bind_eq_some_iff] at read
  obtain ⟨p, hp, page, sub, sum, hs, rfl⟩ := read
  simp [File.View.sub?, File.View.ofByteArray, File.View.ofBytes] at sub
  obtain ⟨_, rfl⟩ := sub
  simp [hp, hs]

theorem nodup {b : ByteArray} {j : Journal} (v : Valid b j) :
    (j.records.map (·.number)).Nodup := by
  have c := v.2.2
  unfold Journal.Conforms at c
  split at c
  · contradiction
  · exact c.2.2.2.2.1

private theorem find_record (rs : List Record) (rec : Record) (hr : rec ∈ rs)
    (nd : (rs.map (·.number)).Nodup) : rs.find? (·.number == rec.number) = some rec := by
  induction rs with
  | nil => simp at hr
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hr with rfl | hit
    · simp
    · have ne : x.number ≠ rec.number := by
        intro eq
        exact fresh (List.mem_map.mpr ⟨rec, hit, eq.symm⟩)
      simpa [List.find?_cons, ne] using ih hit tail

theorem page_iff {b : ByteArray} {j : Journal} (v : Valid b j) (p : Nat) (page : File.View) :
    j.page? p = some page ↔ ∃ rec ∈ j.records, rec.number = p ∧ rec.page = page := by
  unfold Journal.page?
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨rec, e, rfl⟩
    exact ⟨rec, List.mem_of_find?_eq_some e, by simpa using List.find?_some e, rfl⟩
  · rintro ⟨rec, hr, rfl, rfl⟩
    exact ⟨rec, find_record _ _ hr (nodup v), rfl⟩

theorem page_bounds {b : ByteArray} {j : Journal} (v : Valid b j) {p : Nat} {page : File.View}
    (hit : j.page? p = some page) :
    ∃ first, j.segments.head? = some first ∧ 0 < p ∧ p ≤ first.header.originalSize ∧
      p ≠ Locking.lockBytePage first.header.pageSize ∧ page.length = first.header.pageSize := by
  obtain ⟨rec, hr, rfl, rfl⟩ := (page_iff v p page).mp hit
  obtain ⟨s, hs, hr⟩ := List.mem_flatMap.mp hr
  have c := v.2.2
  unfold Journal.Conforms at c
  split at c
  · contradiction
  · next first _ eq =>
      obtain ⟨_, _, ps, os, _, _, _, records⟩ := c.2.2.2.1 s hs
      obtain ⟨lo, hi, lock, size, _⟩ := records rec hr
      exact ⟨first, by simp [eq], lo, os ▸ hi, ps ▸ lock, ps ▸ size⟩

theorem next_bounds (s : Segment) (pos : 0 < s.header.sector) :
    s.dataEnd ≤ s.next ∧ s.next < s.dataEnd + s.header.sector ∧
      s.next % s.header.sector = 0 := by
  have nz : 0 < s.dataEnd := by unfold Segment.dataEnd; omega
  have rem := Nat.mod_lt (s.dataEnd - 1) pos
  have eq := Nat.mod_add_div (s.dataEnd - 1) s.header.sector
  rw [Nat.mul_comm s.header.sector] at eq
  unfold Segment.next
  refine ⟨?_, ?_, by simp⟩ <;> rw [Nat.add_mul, Nat.one_mul] <;> omega

end Silmaril.Proofs.Formats.Sqlite.RollbackJournal
