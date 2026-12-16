module

public import Silmaril.Dwarf.Info.Payload.Defs
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Info.Payload.Fields
import Silmaril.Proofs.Dwarf.Info.Payload.Abbreviation
import Silmaril.Proofs.Dwarf.Info.Payload.Selectors

public section
namespace Silmaril.Proofs.Dwarf.Info.Payload

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Payload
open Wire (Cursor Endian)

variable {e : Endian} {h : Header} {c rest : Cursor}

theorem attributes_iff {ss : List Spec} {attrs : List Attribute} :
    ss.mapM (Read.readAttribute e h) c = .ok (attrs, rest) ↔
      Attributes e h ss c attrs rest := by
  constructor
  · intro ok
    induction ss generalizing attrs c with
    | nil => cases ok; exact .nil
    | cons s ss ih =>
      rw [List.mapM_cons] at ok
      obtain ⟨a, mid, ha, tail⟩ := bind_iff.mp ok
      obtain ⟨as, stop, hs, eq⟩ := bind_iff.mp tail
      cases eq
      exact .cons (readAttribute_iff.mp ha) (ih hs)
  · intro bytes
    induction bytes with
    | nil => rfl
    | cons head _ ih =>
      rw [List.mapM_cons]
      exact bind_iff.mpr ⟨_, _, readAttribute_iff.mpr head, bind_iff.mpr ⟨_, _, ih, rfl⟩⟩

theorem event_sound {table : List Abbreviation} {parent : Option Nat} {ev : Event}
    (ok : Read.event e h table parent c = .ok (ev, rest)) : EventBytes e h table c ev rest := by
  unfold Read.event at ok
  obtain ⟨_, _, eq, tail⟩ := bind_iff.mp ok
  cases eq
  obtain ⟨code, mid, hc, tail⟩ := bind_iff.mp tail
  split at tail
  · rename_i zero
    cases tail
    exact ⟨rfl, rfl, by simpa [eq_of_beq zero] using unsigned_field hc⟩
  · rename_i nonzero
    cases found : table.find? (·.code == code) with
    | none => simp only [found] at tail; contradiction
    | some a =>
      simp only [found] at tail
      have codeEq := List.find?_some found
      obtain ⟨attrs, stop, hs, eq⟩ := bind_iff.mp tail
      cases eq
      exact ⟨rfl, rfl, by simpa using nonzero, a, List.mem_of_find?_eq_some found,
        eq_of_beq codeEq, rfl, rfl, mid, unsigned_field hc, attributes_iff.mp hs⟩

private theorem find_code {table : List Abbreviation} {d : Abbreviation}
    (nd : (table.map Abbreviation.code).Nodup) (mem : d ∈ table) :
    table.find? (·.code == d.code) = some d := by
  induction table with
  | nil => contradiction
  | cons a as ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nd
      have ne : a.code ≠ d.code := fun eq => fresh (List.mem_map.mpr ⟨d, mem, eq.symm⟩)
      simpa [ne] using ih nd mem

theorem event_read {table : List Abbreviation} {parent : Option Nat} {ev : Event}
    (nd : (table.map Abbreviation.code).Nodup) (bytes : EventBytes e h table c ev rest) :
    Read.event e h table parent c = .ok (ev.withParent parent, rest) := by
  unfold Read.event
  refine bind_iff.mpr ⟨c, c, rfl, ?_⟩
  cases ev with
  | close start stop =>
    obtain ⟨rfl, rfl, code⟩ := bytes
    exact bind_iff.mpr ⟨0, rest, field_iff.mpr ((Wire.uleb_iff ..).mpr code), rfl⟩
  | entry d =>
    obtain ⟨pos, stop, nz, a, mem, code, tag, children, mid, num, attrs⟩ := bytes
    refine bind_iff.mpr ⟨d.code, mid, field_iff.mpr ((Wire.uleb_iff ..).mpr num), ?_⟩
    have found := find_code nd mem
    rw [code] at found
    simp only [beq_iff_eq, nz, ↓reduceIte, found]
    refine bind_iff.mpr ⟨d.attrs, rest, attributes_iff.mpr attrs, ?_⟩
    cases d
    dsimp at pos stop tag children
    subst_vars
    rfl

private def Keeps (c rest : Cursor) : Prop := rest.data = c.data ∧ rest.limit = c.limit

private theorem Keeps.trans {i : Cursor} (a : Keeps c i) (b : Keeps i rest) : Keeps c rest :=
  ⟨b.1.trans a.1, b.2.trans a.2⟩

private theorem advance {n : Nat} (h : Wire.Advanced c rest n) : Keeps c rest := ⟨h.1, h.2.1⟩

private theorem field {n w : Nat} (h : Wire.Field e w c n rest) : Keeps c rest :=
  let ⟨_, p, _⟩ := h
  advance p.2.2.2

private theorem unsigned {n : Nat} (h : Unsigned c n rest) : Keeps c rest :=
  let ⟨_, _, leb, _⟩ := h
  advance leb.2.2

private theorem selectors {f g : Nat} (h : Selectors f c g rest) : Keeps c rest := by
  induction h with
  | done => exact ⟨rfl, rfl⟩
  | next u _ ih => exact (unsigned u).trans ih

private theorem encodes {l : Layout} {v : Value} (b : Encodes e l c v rest) : Keeps c rest := by
  cases l with
  | empty => cases b.2; exact ⟨rfl, rfl⟩
  | fixed => obtain ⟨_, x, _⟩ := b; exact field x
  | address => obtain ⟨_, ⟨_, x⟩, _⟩ := b; exact field x
  | unsignedLeb => obtain ⟨_, x, _⟩ := b; exact unsigned x
  | signedLeb => obtain ⟨_, ⟨_, _, _, x, _⟩, _⟩ := b; exact advance x.2.2
  | string => obtain ⟨_, ⟨_, _, x⟩, _⟩ := b; exact advance x
  | block w =>
    obtain ⟨_, mid, _, len, p, _⟩ := b
    have x : Keeps c mid := by cases w <;> first | exact field len | exact unsigned len
    exact x.trans (advance p.2.2.2)

private theorem attributes {ss : List Spec} {as : List Attribute}
    (a : Attributes e h ss c as rest) : Keeps c rest := by
  induction a with
  | nil => exact ⟨rfl, rfl⟩
  | cons hd _ ih =>
    obtain ⟨_, _, _, _, _, sel, _, v⟩ := hd
    exact (selectors sel).trans ((encodes v).trans ih)

theorem event_source {table : List Abbreviation} {ev : Event} (b : EventBytes e h table c ev rest) :
    rest.data = c.data ∧ rest.limit = c.limit := by
  cases ev with
  | close => exact unsigned b.2.2
  | entry =>
    obtain ⟨_, _, _, _, _, _, _, _, _, code, attrs⟩ := b
    exact (unsigned code).trans (attributes attrs)

end Silmaril.Proofs.Dwarf.Info.Payload
