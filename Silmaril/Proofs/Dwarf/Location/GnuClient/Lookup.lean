module

public import Silmaril.Dwarf.Location.GnuClient.Defs
import Silmaril.Dwarf.Info.GnuViews.Thms
import Silmaril.Dwarf.Info.Traversal.Thms
import Silmaril.Proofs.Dwarf.Location.GnuClient.Layout

public section

namespace Silmaril.Proofs.Dwarf.Location.GnuClient

open Silmaril.Dwarf Silmaril.Dwarf.Location.GnuClient

variable {src : Info.Sections} {obj pos : Nat} {idx : Index} {b : Binding}

private theorem record {ts : List Info.Traversal.Table} {u : Info.DebugUnit} {d : Info.Die}
    (h : Info.Traversal.Complete .gnuViews .little src obj .info ⟨ts, [u]⟩)
    (mem : d ∈ u.entries) :
    (Info.Traversal.Index.mk ts [u]).atStart d.pos = some (.event u.header.id (.entry d)) := by
  apply (Info.Traversal.atStart_iff h).mpr
  refine ⟨?_, rfl⟩
  have entry : Info.Event.entry d ∈ Info.Event.entry u.root :: u.body := by
    rcases List.mem_cons.mp mem with rfl | tail
    · simp
    · obtain ⟨ev, m, eq⟩ := List.mem_filterMap.mp tail
      cases ev <;> cases eq
      exact List.mem_cons_of_mem _ m
  simp only [Info.Traversal.Index.records, List.mem_flatMap]
  refine ⟨u, by simp, ?_⟩
  exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, entry, rfl⟩)

private theorem same_die (h : Complete src obj idx) {a b : Binding}
    (ha : a ∈ idx.bindings) (hb : b ∈ idx.bindings)
    (pos : a.owner.die.pos = b.owner.die.pos) : a = b := by
  obtain ⟨_, _, _, _, _, _, info, _, _, _, _, _, _, _, layout, declares⟩ := h
  have da := (declares _).mp (List.mem_map.mpr ⟨_, ha, rfl⟩)
  have db := (declares _).mp (List.mem_map.mpr ⟨_, hb, rfl⟩)
  have hit := record info da.1
  rw [pos, record info db.1] at hit
  have de : b.owner.die = a.owner.die := by simpa using hit
  have attr := db.2.1
  rw [de, da.2.1] at attr
  apply no_alias layout ha hb
  exact .inl (Info.Value.unsigned.inj (congrArg Info.Attribute.value (Option.some.inj attr)))

theorem lookup_iff (h : Complete src obj idx) :
    idx.lookup pos = some b ↔ b ∈ idx.bindings ∧ b.owner.die.pos = pos := by
  constructor
  · intro found
    have p := List.find?_some found
    exact ⟨List.mem_of_find?_eq_some found, beq_iff_eq.mp p⟩
  · rintro ⟨mem, eq⟩
    cases found : idx.lookup pos with
    | none =>
      exact False.elim (List.find?_eq_none.mp found b mem (by simp [eq]))
    | some a =>
      have p := List.find?_some found
      have same := same_die h (List.mem_of_find?_eq_some found) mem
        ((beq_iff_eq.mp p).trans eq.symm)
      rw [same]

theorem linked (h : Complete src obj idx) (hit : idx.lookup pos = some b) :
    Linked src obj idx.unit pos b := by
  obtain ⟨mem, rfl⟩ := (lookup_iff h).mp hit
  obtain ⟨ts, data, size, low, t, next, info, _, bytes, ok, hdr, fmt, empty, _, layout, owners⟩ := h
  have dec := (owners _).mp (List.mem_map.mpr ⟨_, mem, rfl⟩)
  obtain ⟨ps, start, rest, prev, eq, pkt⟩ := prefix_packet layout mem
  exact ⟨dec, ts, data, size, low, ps, rest, info, record info dec.1, bytes, ok,
    rfl, rfl, t, next, start, hdr, fmt, empty, prev, eq, pkt⟩

theorem covered (h : Complete src obj idx) {d : Info.Die} (hd : d ∈ idx.unit.entries)
    {a : Info.Attribute} (present : d.attribute 0x2137 = some a) :
    ∃ b, idx.lookup d.pos = some b ∧ b.owner.die = d ∧ b.owner.pair.source = a := by
  have trace := h
  obtain ⟨_, _, _, _, _, _, _, valid, _, _, _, _, _, _, _, owners⟩ := h
  have p := List.find?_some present
  have name : a.name = 0x2137 := beq_iff_eq.mp p
  obtain ⟨p, ok⟩ := valid idx.unit (by simp) d hd a (List.mem_of_find?_eq_some present) (.inl name)
  have eq := ok.2.2.2.2.2.2.1
  cases p with
  | inlineEntry => simp [eq, Info.GnuViews.Pair.source] at name
  | locations v l =>
    subst a
    have declared : Declared idx.unit ⟨d, v, l⟩ := ⟨hd, present, ok⟩
    obtain ⟨b, mem, pair⟩ := List.mem_map.mp ((owners _).mpr declared)
    exact ⟨b, (lookup_iff trace).mpr ⟨mem, by rw [pair]⟩, by rw [pair], by rw [pair]; rfl⟩

end Silmaril.Proofs.Dwarf.Location.GnuClient
