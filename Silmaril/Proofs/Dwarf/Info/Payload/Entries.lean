module

public import Silmaril.Dwarf.Info.Payload.Defs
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

end Silmaril.Proofs.Dwarf.Info.Payload
