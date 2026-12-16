module

public import Silmaril.Dwarf.Frame.Decoder.Defs
import Silmaril.Dwarf.Frame.Program.Thms
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Frame.Bodies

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

theorem layout {e : Wire.Endian} {c rest : Wire.Cursor} {item : Decode.Entry}
    (h : Decode.EntrySpan e c item rest) :
    item.start = c.pos ∧ item.body.data = c.data ∧ rest.data = c.data ∧
      rest.limit = c.limit ∧ c.pos < item.body.pos ∧ item.body.limit = rest.pos := by
  obtain ⟨f, n, mid, payload, _, hl, ht, hf, start, _⟩ := h
  obtain ⟨hm, _⟩ := Wire.length_span e f c n mid ((Wire.initialLength_iff ..).mp hl)
  obtain ⟨_, ⟨_, _, _, hab⟩, _, _⟩ := hf
  obtain ⟨pd, pp, pe, hr⟩ := ht
  have positive : 0 < f.lengthSize := by cases f <;> decide
  exact ⟨start, hab.1.trans (pd.trans hm.1), hr.1.trans hm.1,
    hr.2.1.trans hm.2.1, by rw [hab.2.2, pp, hm.2.2]; omega,
    hab.2.1.trans (pe.trans hr.2.2.symm)⟩

theorem ordered {e : Wire.Endian} {c : Wire.Cursor} {items : List Decode.Entry}
    (h : Decode.Spans e c items) :
    (∀ i ∈ items, c.pos ≤ i.start ∧ i.body.limit ≤ c.limit ∧ i.body.data = c.data) ∧
      items.Pairwise (fun a b => a.start < b.start ∧ a.body.limit ≤ b.start) := by
  induction h with
  | done => simp
  | @next c rest i is head _ ih =>
    obtain ⟨start, data, rd, rl, lower, upper⟩ := layout head
    have := i.body.bounded.1
    have := rest.bounded.1
    simp only [List.forall_mem_cons, List.pairwise_cons]
    refine ⟨⟨⟨by omega, by omega, data⟩, ?_⟩, ?_, ih.2⟩
    · intro j hj
      obtain ⟨lo, hi, origin⟩ := ih.1 j hj
      exact ⟨by omega, by omega, origin.trans rd⟩
    · intro j hj
      have := (ih.1 j hj).1
      omega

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
    Decode.FrameBytes e item d.fde ∧ (d.offset, d.cieOffset) = (item.start, ptr) ∧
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
        exact ⟨(fields_iff ..).mp hs, rfl, hf, by assumption⟩
  next => contradiction

private theorem described (e : Wire.Endian) (cies : List (Nat × Cie)) (items : List Decode.Entry)
    (ds : List Description) (h : Decode.describe e cies items = .ok ds) :
    (∀ d ∈ ds, ∃ i ∈ items, i.start = d.offset ∧ i.ciePointer = some d.cieOffset ∧
      Decode.FrameBytes e i d.fde) ∧
    DebugFrame.Linked ⟨cies, ds⟩ ∧ ds.map (fun d => (d.offset, d.cieOffset)) =
      items.filterMap (fun i => i.ciePointer.map (fun ptr => (i.start, ptr))) := by
  induction items generalizing ds with
  | nil => simp [Decode.describe] at h; subst ds; simp [DebugFrame.Linked]
  | cons item rest ih =>
    cases hp : item.ciePointer with
    | none =>
      simp only [Decode.describe, hp] at h
      obtain ⟨origins, prev⟩ := ih ds h
      refine ⟨?_, by simpa [hp] using prev⟩
      intro d hd
      obtain ⟨i, hi, ok⟩ := origins d hd
      exact ⟨i, List.mem_cons_of_mem _ hi, ok⟩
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
          obtain ⟨body, key, hd⟩ := linked e cies item ptr d hl
          obtain ⟨origins, hs, keys⟩ := ih tail ht
          refine ⟨?_, ?_, ?_⟩
          · intro d' mem
            rcases List.mem_cons.mp mem with rfl | hm
            · obtain ⟨start, ptrEq⟩ := Prod.mk.inj key
              exact ⟨item, .head _, start.symm, ptrEq.symm ▸ hp, body⟩
            · obtain ⟨i, hi, ok⟩ := origins d' hm
              exact ⟨i, List.mem_cons_of_mem _ hi, ok⟩
          · simp only [DebugFrame.Linked, List.forall_mem_cons]
            exact ⟨hd, hs⟩
          · simp [hp, key, keys]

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
        exact ⟨(described e cies items ds hd).2.1, items, scan_spans e _ items hi, hc, hd⟩

private theorem catalog_keys (e : Wire.Endian) (legacy : Option Width) (items : List Decode.Entry)
    (cies : List (Nat × Cie)) (h : Decode.catalog e legacy items = .ok cies) :
    cies.map Prod.fst = (items.filter (·.ciePointer.isNone)).map Decode.Entry.start ∧
      ∀ p ∈ cies, ∃ i ∈ items.filter (·.ciePointer.isNone),
        i.start = p.1 ∧ Decode.CommonBytes e legacy i p.2 := by
  unfold Decode.catalog at h
  generalize items.filter (·.ciePointer.isNone) = selected at *
  induction selected generalizing cies with
  | nil => simp [pure, Except.pure] at h; subst cies; simp
  | cons i rest ih =>
    rw [List.mapM_cons] at h
    cases hi : Decode.common e legacy i with
    | error err => simp [hi, Except.map, bind, Except.bind] at h
    | ok cie =>
      cases ht : rest.mapM (fun item =>
          (Decode.common e legacy item).map fun cie => (item.start, cie)) with
      | error err => rw [ht] at h; simp [hi, Except.map, bind, Except.bind] at h
      | ok tail =>
        rw [ht] at h
        simp [hi, Except.map, bind, Except.bind, pure, Except.pure] at h
        subst cies
        obtain ⟨keys, origins⟩ := ih tail ht
        refine ⟨by simp [keys], ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨i, .head _, rfl, (common_iff ..).mp hi⟩
        · obtain ⟨j, hj, ok⟩ := origins p hp
          exact ⟨j, List.mem_cons_of_mem _ hj, ok⟩

theorem decode_inventory (e : Wire.Endian) (bs : ByteArray) (s : DebugFrame)
    {legacyWidth : Option Width} (h : decodeFrame e bs legacyWidth = .ok s) :
    ∃ items, Decode.Spans e (.ofBytes bs) items ∧
      s.cies.map Prod.fst = (items.filter (·.ciePointer.isNone)).map Decode.Entry.start ∧
      s.descriptions.map (fun d => (d.offset, d.cieOffset)) =
        items.filterMap (fun i => i.ciePointer.map (fun ptr => (i.start, ptr))) := by
  obtain ⟨items, hs, hc, hd⟩ := (decode_spec e bs s h).2
  exact ⟨items, hs, (catalog_keys _ _ _ _ hc).1, (described _ _ _ _ hd).2.2⟩

theorem program_origins (e : Wire.Endian) (bs : ByteArray) (s : DebugFrame)
    {legacyWidth : Option Width} (h : decodeFrame e bs legacyWidth = .ok s) :
    ∃ items, Decode.Spans e (.ofBytes bs) items ∧ s.ProgramOrigins e legacyWidth items := by
  obtain ⟨items, hs, hc, hd⟩ := (decode_spec e bs s h).2
  refine ⟨items, hs, ?_, (described _ _ _ _ hd).1⟩
  intro p hp
  obtain ⟨i, hi, offset, body⟩ := (catalog_keys _ _ _ _ hc).2 p hp
  obtain ⟨mem, id⟩ := List.mem_filter.mp hi
  exact ⟨i, mem, offset, by simpa using id, body⟩

theorem source_links (e : Wire.Endian) (bs : ByteArray) (s : DebugFrame)
    {legacyWidth : Option Width} (h : decodeFrame e bs legacyWidth = .ok s) :
    ∃ items, Decode.Spans e (.ofBytes bs) items ∧
      ∀ d ∈ s.descriptions, ∃ src ∈ items, ∃ target ∈ items,
        src.start = d.offset ∧ src.ciePointer = some d.cieOffset ∧
          target.start = d.cieOffset ∧ target.ciePointer = none := by
  obtain ⟨items, hs, hc, hd⟩ := decode_inventory e bs s h
  refine ⟨items, hs, ?_⟩
  intro d hm
  have df : (d.offset, d.cieOffset) ∈ s.descriptions.map (fun d => (d.offset, d.cieOffset)) :=
    List.mem_map.mpr ⟨d, hm, rfl⟩
  rw [hd, List.mem_filterMap] at df
  obtain ⟨src, hsrc, hp⟩ := df
  have key : src.start = d.offset ∧ src.ciePointer = some d.cieOffset := by
    cases hptr : src.ciePointer <;> simp_all
  have link := ((decode_spec e bs s h).1 d hm).1
  have filtered : (d.cieOffset, d.fde.cie) ∈ s.cies.filter (fun p => p.1 == d.cieOffset) := by
    simp [link]
  have ck : d.cieOffset ∈ s.cies.map Prod.fst :=
    List.mem_map.mpr ⟨_, (List.mem_filter.mp filtered).1, rfl⟩
  rw [hc, List.mem_map] at ck
  obtain ⟨target, hit, offset⟩ := ck
  obtain ⟨ht, kind⟩ := List.mem_filter.mp hit
  exact ⟨src, hsrc, target, ht, key.1, key.2, offset, by simpa using kind⟩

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
