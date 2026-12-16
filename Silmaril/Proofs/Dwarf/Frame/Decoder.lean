module

public import Silmaril.Dwarf.Frame.Decoder.Defs
import Silmaril.Dwarf.Frame.Program.Thms
import Silmaril.Dwarf.Wire.Thms

public section

namespace Silmaril.Proofs.Dwarf.Frame

open Silmaril.Dwarf Silmaril.Dwarf.Frame

theorem entry_iff (e : Wire.Endian) (c : Wire.Cursor) (item : Decode.Entry)
    (rest : Wire.Cursor) :
    Decode.entry e c = .ok (item, rest) ↔ Decode.EntrySpan e c item rest := by
  constructor
  · intro h
    simp only [Decode.entry, Wire.contribution] at h
    cases hl : Wire.initialLength e c with
    | error err => simp [hl] at h
    | ok result =>
      obtain ⟨⟨fmt, n⟩, start⟩ := result
      cases ht : Wire.take n start with
      | error err => simp [hl, ht] at h
      | ok split =>
        obtain ⟨payload, tail⟩ := split
        cases hu : Wire.uint e fmt.offsetSize payload with
        | error err => simp [hl, ht, Wire.offset, hu] at h
        | ok field =>
          obtain ⟨id, body⟩ := field
          simp only [hl, ht, Wire.offset, hu, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨fmt, n, start, payload, id, hl, (Wire.take_iff ..).mp ht,
            (Wire.uint_iff ..).mp hu, rfl, rfl⟩
  · rintro ⟨fmt, n, start, payload, id, hl, ht, hu, hs, hp⟩
    rw [← Wire.take_iff] at ht
    rw [← Wire.uint_iff] at hu
    simp only [Decode.entry, Wire.contribution, hl, ht, Wire.offset, hu, ← hp, ← hs]

private theorem loop_spans (e : Wire.Endian) (fuel : Nat) (c : Wire.Cursor)
    (acc items : List Decode.Entry)
    (h : Decode.stream.loop (Decode.entry e) fuel c acc = .ok items) :
    ∃ tail, Decode.Spans e c tail ∧ items = acc.reverse ++ tail := by
  induction fuel generalizing c acc with
  | zero =>
    simp only [Decode.stream.loop] at h
    split at h
    · exact ⟨[], .done (by assumption), by simpa using h.symm⟩
    · contradiction
  | succ n ih =>
    simp only [Decode.stream.loop] at h
    split at h
    · exact ⟨[], .done (by assumption), by simpa using h.symm⟩
    · cases he : Decode.entry e c with
      | error err => simp [he, bind, Except.bind] at h
      | ok result =>
        obtain ⟨item, rest⟩ := result
        simp only [he, bind, Except.bind] at h
        obtain ⟨tail, spans, eq⟩ := ih rest (item :: acc) h
        exact ⟨item :: tail, .next ((entry_iff ..).mp he) spans, by simpa using eq⟩

theorem scan_spans (e : Wire.Endian) (c : Wire.Cursor) (items : List Decode.Entry)
    (h : Decode.stream (Decode.entry e) c = .ok items) : Decode.Spans e c items := by
  obtain ⟨tail, spans, eq⟩ := loop_spans e c.remaining c [] items h
  rw [eq]
  exact spans

private theorem linked (e : Wire.Endian) (cies : List (Nat × Cie)) (item : Decode.Entry)
    (ptr : Nat) (d : Description) (h : Decode.link e cies item ptr = .ok d) :
    cies.filter (fun p => p.1 == d.cieOffset) = [(d.cieOffset, d.fde.cie)] ∧
      d.fde.compile = .ok d.table := by
  unfold Decode.link at h
  split at h
  next off cie hf =>
    have hm : (off, cie) ∈ cies.filter (fun p => p.1 == ptr) := by simp [hf]
    have eq : off = ptr := by simpa using (List.mem_filter.mp hm).2
    subst off
    cases hs : Decode.fields e item cie with
    | error err => simp [hs, Except.bind] at h
    | ok fields =>
      obtain ⟨start, size, ops⟩ := fields
      simp only [hs, Except.bind] at h
      split at h
      · contradiction
      · injection h with hd
        subst d
        exact ⟨hf, by assumption⟩
  next => contradiction

private theorem described (e : Wire.Endian) (cies : List (Nat × Cie)) (items : List Decode.Entry)
    (ds : List Description) (h : Decode.describe e cies items = .ok ds) :
    DebugFrame.Linked ⟨cies, ds⟩ := by
  induction items generalizing ds with
  | nil => simp [Decode.describe] at h; subst ds; simp [DebugFrame.Linked]
  | cons item rest ih =>
    cases hp : item.ciePointer with
    | none => exact ih ds (by simpa [Decode.describe, hp] using h)
    | some ptr =>
      simp only [Decode.describe, hp] at h
      cases hl : Decode.link e cies item ptr with
      | error err => simp [hl, Except.bind] at h
      | ok d =>
        cases ht : Decode.describe e cies rest with
        | error err => simp [hl, ht, Except.bind, Except.map] at h
        | ok tail =>
          simp [hl, ht, Except.bind, Except.map] at h
          subst ds
          simp only [DebugFrame.Linked, List.forall_mem_cons]
          exact ⟨linked e cies item ptr d hl, ih tail ht⟩

theorem decode_spec (e : Wire.Endian) (bs : ByteArray) (s : DebugFrame)
    {legacyWidth : Option Width} (h : decodeFrame e bs legacyWidth = .ok s) :
    s.Linked ∧ ∃ items, Decode.Spans e (.ofBytes bs) items ∧
      Decode.catalog e legacyWidth items = .ok s.cies ∧
      Decode.describe e s.cies items = .ok s.descriptions := by
  unfold decodeFrame at h
  cases hi : Decode.stream (Decode.entry e) (.ofBytes bs) with
  | error err => simp [hi, Except.bind] at h
  | ok items =>
    cases hc : Decode.catalog e legacyWidth items with
    | error err => simp [hi, hc, Except.bind] at h
    | ok cies =>
      cases hd : Decode.describe e cies items with
      | error err => simp [hi, hc, hd, Except.bind, Except.map] at h
      | ok ds =>
        simp [hi, hc, hd, Except.bind, Except.map] at h
        subst s
        exact ⟨described e cies items ds hd, items, scan_spans e _ items hi, hc, hd⟩

theorem section_at (s : DebugFrame) (linked : s.Linked) (pc : Nat) (m : Machine)
    (snap : Snapshot) (eval : Evaluator) :
    s.validateAt pc m snap eval = .ok () ↔ s.CorrectAt pc m snap eval := by
  unfold DebugFrame.validateAt DebugFrame.CorrectAt
  cases hits : s.covering pc with
  | nil => simp
  | cons d rest =>
    cases rest with
    | cons _ _ => simp
    | nil =>
      have hm : d ∈ s.covering pc := by simp [hits]
      have hc := (linked d (List.mem_filter.mp hm).1).2
      simpa using d.fde.validateAt_iff d.table hc pc m snap eval

end Silmaril.Proofs.Dwarf.Frame
