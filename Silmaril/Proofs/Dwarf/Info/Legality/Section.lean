module

public import Silmaril.Dwarf.Info.Legality.Defs
import Silmaril.Dwarf.Info.Thms
import Silmaril.Dwarf.Info.Traversal.Thms
import Silmaril.Proofs.Dwarf.Info.Legality.Sibling
import Silmaril.Proofs.Dwarf.Info.Legality.Targets

public section
namespace Silmaril.Proofs.Dwarf.Info.Legality

open Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Legality

variable {p : Profile} {inputs : List Input} {s : Input} {idx : Traversal.Index}
variable {us : List DebugUnit} {u : DebugUnit} {d : Die} {a : Attribute}
variable {cat : Catalog} {sup : List Supplement}

private theorem read_sound (ok : readUnits p inputs = .ok us) : Traversed p inputs us := by
  induction inputs generalizing us with
  | nil => cases ok; exact .nil
  | cons s rest ih =>
    cases h : Traversal.decode p s.endian s.sections s.objectId s.space <;>
      simp [readUnits, h] at ok
    · contradiction
    · cases g : readUnits p rest <;> simp [g] at ok
      · contradiction
      · cases ok; exact .cons (Traversal.decode_complete h) (ih g)

theorem decode_sound (ok : Legality.decode p inputs sup = .ok cat) :
    Certified p inputs sup cat := by
  unfold Legality.decode at ok
  split at ok
  · cases h : readUnits p inputs <;> simp [h] at ok
    · contradiction
    · rename_i units
      change (check ⟨units, sup⟩).bind (fun _ => .ok ⟨units, sup⟩) = .ok cat at ok
      cases g : check ⟨units, sup⟩ <;> simp [g] at ok
      · contradiction
      · cases ok; exact ⟨by assumption, rfl, read_sound h, check_sound g⟩
  · contradiction

private theorem source (bytes : Traversed p inputs us) (hu : u ∈ us) :
    ∃ s ∈ inputs, ∃ idx, s.Complete p idx ∧ u ∈ idx.units := by
  induction bytes with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_append.mp hu with first | later
    · exact ⟨_, .head _, _, h, first⟩
    · obtain ⟨s, hs, idx, hi, mem⟩ := ih later
      exact ⟨s, .tail _ hs, idx, hi, mem⟩

private theorem included (bytes : Traversed p inputs us) (hs : s ∈ inputs)
    (trace : s.Complete p idx) (hu : u ∈ idx.units) : u ∈ us := by
  induction bytes with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp hs with rfl | later
    · cases Traversal.complete_unique trace h
      exact List.mem_append_left _ hu
    · exact List.mem_append_right _ (ih later)

theorem all_entries (ok : Certified p inputs sup cat) (hs : s ∈ inputs)
    (trace : s.Complete p idx) :
    ∀ u ∈ idx.units, Primary u ∧ ∀ d ∈ u.entries, EntryOK cat u d := by
  exact fun u hu => ok.legal u (included ok.bytes hs trace hu)

theorem resolved_start {id : UnitId} {r : Reference} {t : Target}
    (ok : Certified p inputs sup cat) (link : Resolved cat id r t) : AtEntry p inputs t := by
  obtain ⟨_, _, _, _, atDst⟩ := link
  obtain ⟨hu, _, hd, _⟩ := target_mem atDst
  obtain ⟨s, hs, idx, h, mem⟩ := source ok.bytes hu
  refine ⟨s, hs, idx, h, mem, event_start (x := .entry t.die) h mem ?_⟩
  rcases List.mem_cons.mp hd with root | child
  · rw [root]; exact .head _
  · obtain ⟨ev, he, eq⟩ := List.mem_filterMap.mp child
    cases ev <;> simp [Event.die?] at eq
    subst_vars
    exact .tail _ he

theorem sibling_target (ok : Certified p inputs sup cat) (hs : s ∈ inputs)
    (trace : s.Complete p idx) (hu : u ∈ idx.units) (hd : d ∈ u.entries)
    (ha : a ∈ d.attrs) (name : a.name = 0x01) :
    ∃ r x i, a.reference? = some r ∧ Sibling u d r x ∧
      Points u.header.id r i ∧ idx.atStart i = some (.event u.header.id x) := by
  have valid := ((all_entries ok hs trace u hu).2 d hd).2 a ha
  cases h : a.reference? <;> simp [AttributeOK, NeedsReference, h, name] at valid
  obtain ⟨x, rel⟩ := valid
  obtain ⟨i, pos, hit⟩ := sibling_start trace hu rel
  exact ⟨_, x, i, rfl, rel, pos, hit⟩

theorem type_target (ok : Certified p inputs sup cat) (hs : s ∈ inputs)
    (trace : s.Complete p idx) (hu : u ∈ idx.units) (hd : d ∈ u.entries)
    (ha : a ∈ d.attrs) (name : a.name = 0x49) :
    ∃ r t, a.reference? = some r ∧ Resolved cat u.header.id r t ∧ AtEntry p inputs t ∧
      t.die.tag ∈ typeTags t.owner.header.version ∧
      (u.header.id, d.pos) ≠ (t.owner.header.id, t.die.pos) := by
  have valid := ((all_entries ok hs trace u hu).2 d hd).2 a ha
  obtain ⟨r, t, ref, link, role⟩ := reference_target valid (.inl (by simp [name])) (by simp [name])
  exact ⟨r, t, ref, link, resolved_start ok link, role.1 name⟩

theorem signature_target (ok : Certified p inputs sup cat) (hs : s ∈ inputs)
    (trace : s.Complete p idx) (hu : u ∈ idx.units) (hd : d ∈ u.entries)
    (ha : a ∈ d.attrs) (name : a.name = 0x69) :
    ∃ sig n t, a.reference? = some (.signature sig) ∧
      Resolved cat u.header.id (.signature sig) t ∧ AtEntry p inputs t ∧
      t.owner.header.kind.primary = some (sig, n) ∧ t.die.pos = t.owner.header.id.start + n ∧
      t.die.tag = d.tag ∧ t.die.tag ∈ typeTags t.owner.header.version := by
  have valid := ((all_entries ok hs trace u hu).2 d hd).2 a ha
  obtain ⟨r, t, ref, link, role⟩ := reference_target valid (.inl (by simp [name])) (by simp [name])
  obtain ⟨form, _, tag, typ⟩ := role.2.1 name
  have sig : ∃ sig, r = .signature sig := by
    cases val : a.value <;> simp [Attribute.reference?, form, val] at ref
    exact ⟨_, ref.symm⟩
  obtain ⟨sig, rfl⟩ := sig
  obtain ⟨_, _, n, prim, pos⟩ := signature_sound link
  exact ⟨sig, n, t, ref, link, resolved_start ok link, prim, pos, tag, typ⟩

end Silmaril.Proofs.Dwarf.Info.Legality
