module

public import Silmaril.Dwarf.Package.Catalog.Defs
import Silmaril.Dwarf.Package.Units.Thms

public section
namespace Silmaril.Proofs.Dwarf.Package.Catalog

open Silmaril.Dwarf Silmaril.Dwarf.Package
variable {b : Bundle} {sig : Nat}

theorem origin {r : UnitRow} {src : Input} {d : Directory} {p : Info.Profile}
    (h : r.Backed src d p) :
    ∃ x, d.cell? r.key .info = some x ∧
      r.unit.header.id = ⟨src.objectId, .dwo, x.start.value⟩ ∧ r.unit.header.stop = x.stop ∧
      r.unit.header.kind = r.raw.header.kind ∧ r.key.matches r.raw.header.kind := by
  obtain ⟨x, _, hc, _, ⟨_, hi, he, hk⟩, _, _, _, hv⟩ := h
  obtain ⟨_, _, hh, _⟩ := Local.view?_entries hv
  refine ⟨x, hc, ?_, ?_, ?_, hk⟩ <;> simp [hh, hi, he, Entry.stop]

theorem primary_mem {c : Types.Signatures.Context} {us : List Info.DebugUnit}
    {ts : List Info.Target} {u : Info.DebugUnit}
    (h : Types.Signatures.Primaries c us ts) (hm : u ∈ us) :
    ∃ t, Types.Signatures.Primary c u t := by
  induction h with
  | nil => simp at hm
  | cons head _ ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨_, head⟩
    · exact ih hm

theorem primary (h : b.Valid) (hs : sig ∈ b.dir.tu.rows.toList) :
    ∃ r ∈ b.rows, ∃ x n t, r.key = ⟨.tu, sig⟩ ∧ b.dir.cell? r.key .info = some x ∧
      r.raw.header.kind = .splitType sig n ∧ r.unit.header.kind = .splitType sig n ∧
      Types.Signatures.Primary b.types r.unit t ∧ t.die.pos = x.start.value + n := by
  have hk : Key.mk .tu sig ∈ b.rows.map UnitRow.key := by
    rw [h.2.1]
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨sig, hs, rfl⟩))
  obtain ⟨r, hr, he⟩ := List.mem_map.mp hk
  obtain ⟨x, hx, hi, _, hu, matchKey⟩ := origin (h.2.2.1 r hr)
  have split : ∃ n, r.raw.header.kind = .splitType sig n := by
    cases ha : r.raw.header.kind <;> simp [ha, Key.matches, he] at matchKey
    simp [matchKey]
  obtain ⟨n, hn⟩ := split
  have hm : r.unit ∈ b.types.typeUnits := List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, by simp [hu, hn, Info.Kind.primary]⟩
  obtain ⟨_, _, _, checked⟩ := h.2.2.2
  obtain ⟨t, ht⟩ := primary_mem checked hm
  refine ⟨r, hr, x, n, t, he, hx, hn, hu.trans hn, ht, ?_⟩
  obtain ⟨_, _, _, hkind, _, _, hpos, _⟩ := ht
  simp [hu, hn, Info.Kind.primary] at hkind
  simpa [hi, hkind.2] using hpos

end Silmaril.Proofs.Dwarf.Package.Catalog
