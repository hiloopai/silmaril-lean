module

public import Silmaril.Dwarf.Macros.Objects
import Silmaril.Dwarf.Line.Thms
import Silmaril.Dwarf.Info.Thms
import Silmaril.Proofs.Dwarf.Macros.Files
import Silmaril.Proofs.Dwarf.Macros.Grammar

public section
namespace Silmaril.Proofs.Dwarf.Macros
open Silmaril.Dwarf Silmaril.Dwarf.Macros

theorem require_ok {α : Type} (label : String) (v : Option α) (x : α) :
    requireSome label v = .ok x ↔ v = some x := by
  cases v <;> simp [requireSome]

variable {image : Line.Image} {cu : Info.DebugUnit} {p : Profile}

theorem macroOffset_sound {n : Nat} (ok : macroOffset cu p = .ok n) :
    cu.root.attribute p.attribute = some ⟨p.attribute, 0x17, .unsigned n⟩ := by
  unfold macroOffset at ok
  split at ok
  · split at ok <;> simp_all
  · contradiction
  · contradiction

theorem selectRoot_sound {s : Selection} (ok : selectRoot image cu p = .ok s) :
    Selected image cu p s := by
  simp only [selectRoot, bind_ok, mapError_ok, require_ok] at ok
  obtain ⟨off, attr, bs, data, us, enc, root, selected, eq⟩ := ok
  cases Except.ok.inj eq
  have unique := (Info.select_iff ..).mp selected
  have heq : root.start = off := of_decide_eq_true (Info.selected_mem unique).2
  subst off
  exact ⟨macroOffset_sound attr, ⟨bs, data, (scanSection_iff ..).mp enc⟩, unique⟩

theorem load_sound {start : Nat} {split : Bool} {home : Home}
    (ok : load image start split = .ok home) : Linked image start split home := by
  cases split <;> simp only [load, Bool.false_eq_true, ↓reduceIte, bind_ok, mapError_ok, require_ok] at ok
  · obtain ⟨ut, source, s, sel, eq⟩ := ok
    cases Except.ok.inj eq
    exact ⟨rfl, Line.openUnit_sound source, selectRoot_sound sel⟩
  · obtain ⟨cu, hc, s, sel, off, header, ut, table, eq⟩ := ok
    cases Except.ok.inj eq
    have ht := splitTable_sound table
    cases ht.1
    exact ⟨rfl, splitCU_sound hc, selectRoot_sound sel, off, header, ht⟩

theorem descriptor_sound {a : Info.Supplement} (ok : descriptor image = .ok a) :
    Descriptor image a := by
  simpa only [descriptor, Descriptor, bind_ok, mapError_ok, require_ok] using ok

theorem pair_sound {other : Line.Image} {peer : Peer} (ok : pair image other = .ok peer) :
    peer.image = other ∧ Paired image peer := by
  simp only [pair, bind_ok, mapError_ok] at ok
  obtain ⟨a, ha, b, hb, id, linked, ok⟩ := ok
  split at ok
  · subst id
    have hd := Info.supplementFor_sound linked
    cases hsec : other.sections .macroInfo with
    | none =>
      simp [hsec] at ok
      subst peer
      exact ⟨rfl, ⟨a, b, descriptor_sound ha, descriptor_sound hb, hd⟩, by simp [hsec]⟩
    | some bs =>
      simp only [hsec, bind_ok, mapError_ok] at ok
      obtain ⟨us, decoded, eq⟩ := ok
      cases Except.ok.inj eq
      refine ⟨rfl, ⟨a, b, descriptor_sound ha, descriptor_sound hb, hd⟩, ?_⟩
      simpa [hsec] using (scanSection_iff ..).mp decoded
  · contradiction

end Silmaril.Proofs.Dwarf.Macros
