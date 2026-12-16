module

public import Silmaril.Dwarf.Info.Framing.Defs
import Silmaril.Dwarf.Info.Payload.Thms
import Silmaril.Dwarf.Info.Traversal.Thms
import Silmaril.Proofs.Dwarf.Info.Framing.Events
import Silmaril.Proofs.Dwarf.Info.Framing.Path

public section
namespace Silmaril.Proofs.Dwarf.Info.Framing

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Framing
open Traversal (Table Index Record)
variable {s : Session} {p : Profile} {e : Wire.Endian} {sec : Sections} {obj : Nat} {sp : Space}
variable {idx : Index} {u : DebugUnit}

private theorem infer_same (raw : Header) (tag : Nat) (data : ByteArray) (e : Wire.Endian) :
    let h := raw.infer tag
    h.id = raw.id ∧ h.first = raw.first ∧ h.stop = raw.stop ∧ h.abbrevOffset = raw.abbrevOffset ∧
      (h.Encoded e data ↔ raw.Encoded e data) := by
  dsimp only [Header.infer]
  split
  · rename_i ok
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    cases raw
    cases ok.1.1
    cases ok.1.2
    exact ⟨rfl, rfl, rfl, rfl, Iff.rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, Iff.rfl⟩

private theorem one {t : Table} {i : Nat} (id : u.header.id = ⟨s.objectId, s.space, i⟩)
    (wf : u.WellFormed p) (origin : Payload.HeaderOrigin s.endian s.data u)
    (image : u.header.Encoded s.endian s.data)
    (find : s.tables.find? (·.extent.start == u.header.abbrevOffset) = some t)
    (nd : (t.declarations.map Abbreviation.code).Nodup)
    {a b : Wire.Cursor} (d : a.data = s.data) (pos : a.pos = u.header.first)
    (lim : a.limit = u.header.stop)
    (evs : Payload.Events s.endian u.header t.declarations a (.entry u.root :: u.body) b) :
    Path s ⟨i, none⟩ ((Traversal.records u).map project) ⟨u.header.stop, none⟩ := by
  obtain ⟨c, fmt, body, _, raw, first, hd, hp, hl, len, hdr, fp, inf⟩ := origin
  have facts := infer_same raw u.root.tag s.data s.endian
  rw [inf] at facts
  obtain ⟨rid, fst, stop, off, enc⟩ := facts
  have cur := cursor_ok hd
  rw [hp, hl, id] at cur
  rw [id] at hdr
  have startPos : u.header.id.start = i := congrArg UnitId.start id
  have lt : i < u.header.first := by
    by_cases hv : u.header.version = .v4 <;>
      simp only [Header.first, beq_iff_eq, hv, ↓reduceIte, startPos] <;> omega
  have fits := wf.2.1
  have nonempty : raw.first < raw.stop := by
    obtain ⟨eq, lo, hi, _⟩ := fits
    omega
  have rawFirst := fp.trans (fits.1.trans fst)
  have proj : project (.header raw) = project (.header u.header) := by
    simp [project, Record.extent, rid, fst]
  rw [off] at find
  have read : s.read ⟨i, none⟩ =
      .ok (project (.header u.header), ⟨u.header.first, some ⟨raw, t, 0⟩⟩) := by
    simp [Session.read, bind, Except.bind, cur, len, hdr, enc.mp image, rawFirst, nonempty,
      find, proj, fst]
    rfl
  simp only [Traversal.records, List.map_cons, List.map_map, Function.comp_def]
  refine .cons (step_ok read startPos lt rfl (Nat.le_trans image.2.1 image.2.2.1)) ?_
  exact root inf nd wf evs d pos lim

private theorem inputs (ok : Traversal.decode p e sec obj sp = .ok idx) :
    ∃ data, sec sp.sectionId = some data ∧
      start p e sec obj sp = .ok ⟨e, obj, sp, data, idx.tables⟩ ∧
      ∀ u ∈ idx.units, Payload.HeaderOrigin e data u := by
  unfold Traversal.decode at ok
  split at ok
  · contradiction
  · rename_i abbr ha
    split at ok
    · contradiction
    · rename_i ts ht
      split at ok
      · contradiction
      · rename_i us hu
        split at ok
        · cases ok
          obtain ⟨data, hd, all⟩ := Payload.decode_origins hu
          exact ⟨data, hd, by simp [start, ha, hd, ht], fun u mem => (all u mem).2⟩
        · contradiction

theorem strict_path (ok : Traversal.decode p e sec obj sp = .ok idx) :
    ∃ s, start p e sec obj sp = .ok s ∧
      Path s initial (idx.records.map project) ⟨s.data.size, none⟩ := by
  obtain ⟨data, hd, init, orig⟩ := inputs ok
  obtain ⟨abbr, _, ha, hd', run, cov, backed⟩ := Traversal.decode_complete ok
  cases Option.some.inj (hd.symm.trans hd')
  let s : Session := ⟨e, obj, sp, data, idx.tables⟩
  have aux (us : List DebugUnit) (pos : Nat) (mem : ∀ u ∈ us, u ∈ idx.units)
      (cover : Covers p obj sp data.size pos us) :
      Path s ⟨pos, none⟩ ((us.flatMap Traversal.records).map project) ⟨data.size, none⟩ := by
    induction us generalizing pos with
    | nil => cases cover; exact .nil _
    | cons u us ih =>
      obtain ⟨first, rest⟩ := List.forall_mem_cons.mp mem
      obtain ⟨img, t, mt, atEq, a, b, d, lo, hi, evs⟩ := backed u first
      have lookup := (Traversal.tableAt_exact ok).mpr ⟨abbr, _, ha, run, mt, atEq⟩
      have unit := one (s := s) cover.1 cover.2.1 (orig u first) img lookup
        (Traversal.table_codes run mt) d lo hi evs
      simp only [List.flatMap_cons, List.map_append]
      exact append unit (ih _ rest cover.2.2)
  exact ⟨s, init, aux idx.units 0 (fun _ h => h) cov⟩

theorem strict_scan (ok : Traversal.decode p e sec obj sp = .ok idx) :
    ∃ s, start p e sec obj sp = .ok s ∧
      s.scan = .ok (idx.records.map project, ⟨s.data.size, none⟩) := by
  obtain ⟨s, init, path⟩ := strict_path ok
  have bound := length_bound path (Nat.zero_le _)
  refine ⟨s, init, whole path (by simp [Session.finished]) ?_⟩
  dsimp only [initial] at bound
  omega

theorem lookup_map (idx : Index) (n : Nat) :
    atStart (idx.records.map project) n = (idx.atStart n).map project := by
  have key (r : Record) : (project r).extent = r.extent := by
    cases r with
    | header => rfl
    | event _ ev => cases ev <;> rfl
  simp [atStart, Traversal.Index.atStart, List.find?_map, Function.comp_def, key]

end Silmaril.Proofs.Dwarf.Info.Framing
