module

public import Silmaril.Dwarf.Info.Legality.Targets
import Silmaril.Dwarf.Info.Thms
import Silmaril.Proofs.Dwarf.Info.Legality.Sibling

public section
namespace Silmaril.Proofs.Dwarf.Info.Legality

open Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Legality

variable {cat : Catalog} {u : DebugUnit} {d : Die} {a : Attribute}

private theorem each {α : Type} {xs : List α} {f : α → Except Error Unit}
    (ok : xs.forM f = .ok ()) : ∀ x ∈ xs, f x = .ok () := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : f x <;> simp [List.forM, h] at ok
    · contradiction
    simpa using And.intro h (ih ok)

private theorem attribute_sound (ok : checkAttribute cat u d a = .ok ()) :
    AttributeOK cat u d a := by
  unfold checkAttribute at ok
  unfold AttributeOK
  cases ref : a.reference? <;> simp only [ref] at ok ⊢
  · split at ok <;> simp_all
  · rename_i r
    by_cases sib : a.name = 0x01 <;> simp only [sib, ↓reduceIte] at ok ⊢
    · cases h : sibling u d r with
      | error => simp [h, Except.map] at ok
      | ok x => exact ⟨x, sibling_sound h⟩
    · cases h : cat.resolve u.header.id r with
      | error => simp [h] at ok
      | ok t =>
        simp only [h] at ok
        split at ok
        · exact ⟨t, resolve_sound h, by assumption⟩
        · contradiction

private theorem primary_sound (ok : checkPrimary u = .ok ()) : Primary u := by
  intro sig n prim
  simp only [checkPrimary, prim] at ok
  cases h : select "primary type" u.entries (·.pos == u.header.id.start + n) with
  | error => simp [h] at ok
  | ok d =>
    simp only [h] at ok
    split at ok
    · exact ⟨d, (select_iff ..).mp h, by assumption⟩
    · contradiction

theorem check_sound (ok : check cat = .ok ()) : Legal cat := by
  intro u hu
  have unit := each ok u hu
  cases pr : checkPrimary u <;> simp [checkUnit, pr] at unit
  · contradiction
  refine ⟨primary_sound pr, fun d hd => ?_⟩
  have entry := each unit d hd
  unfold checkEntry at entry
  split at entry
  · exact ⟨by assumption, fun a ha => attribute_sound (each entry a ha)⟩
  · contradiction

theorem reference_target (ok : AttributeOK cat u d a) (need : NeedsReference u a)
    (other : a.name ≠ 0x01) :
    ∃ r t, a.reference? = some r ∧ Resolved cat u.header.id r t ∧ Role u d a t := by
  cases h : a.reference? <;> simp [AttributeOK, h, need, other] at ok
  obtain ⟨t, link, role⟩ := ok
  exact ⟨_, t, rfl, link, role⟩

theorem imported_unit (ok : EntryOK cat u d) (tag : d.tag = 0x3d) :
    ∃ a ∈ d.attrs, ∃ r t, a.name = 0x18 ∧ a.reference? = some r ∧
      Resolved cat u.header.id r t ∧ t.owner.header.id ≠ u.header.id ∧
      t.owner.header.kind ∈ [.compile, .partialUnit] ∧ t.die = t.owner.root := by
  obtain ⟨a, ha, name⟩ := ok.1 tag
  obtain ⟨r, t, ref, link, role⟩ :=
    reference_target (ok.2 a ha) (.inl (by simp [name])) (by simp [name])
  exact ⟨a, ha, r, t, name, ref, link, role.2.2 ⟨tag, name⟩⟩

end Silmaril.Proofs.Dwarf.Info.Legality
