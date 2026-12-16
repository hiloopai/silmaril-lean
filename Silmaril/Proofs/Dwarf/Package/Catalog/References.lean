module

public import Silmaril.Dwarf.Package.Catalog.Defs
import Silmaril.Dwarf.Package.Units.Thms
import Silmaril.Dwarf.Info.Thms

public section
namespace Silmaril.Proofs.Dwarf.Package.Catalog

open Silmaril.Dwarf Silmaril.Dwarf.Package
variable {l : Local} {a : Info.Attribute} {ref : Info.Reference} {b : Bundle} {r : UnitRow}

theorem unchanged (hr : a.reference? = some ref) : l.attribute? a = some a := by
  unfold Info.Attribute.reference? at hr
  split at hr <;> simp_all [Local.attribute?, Info.formClasses]

theorem image_mem {α β : Type} {f : α → Option β} {xs : List α} {ys : List β} {x : α}
    (hm : x ∈ xs) (h : xs.mapM f = some ys) : ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    simp [List.mapM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, rest, hs, rfl⟩ := h
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨y, by simp, hy⟩
    · obtain ⟨z, hz, he⟩ := ih hm hs
      exact ⟨z, by simp [hz], he⟩

theorem original_ref {raw : Info.Die} (valid : b.Valid) (hm : r ∈ b.rows)
    (hd : raw ∈ r.raw.entries) (ha : a ∈ raw.attrs) (hr : a.reference? = some ref) :
    ∃ view ∈ r.unit.entries, view.pos = r.unit.header.id.start + raw.pos ∧ a ∈ view.attrs ∧
      ∃ target, Info.Resolved b.info.catalog r.unit.header.id ref target := by
  obtain ⟨cell, _, _, _, _, _, _, _, hv⟩ := valid.2.2.1 r hm
  obtain ⟨_, _, hh, entries⟩ := Local.view?_entries hv
  obtain ⟨view, hview, he⟩ := image_mem hd entries
  simp [Local.die?, bind, Option.bind_eq_some_iff] at he
  obtain ⟨attrs, hattrs, rfl⟩ := he
  obtain ⟨out, has, hin⟩ := image_mem ha hattrs
  rw [unchanged hr] at hin
  cases Option.some.inj hin
  refine ⟨_, hview, by rw [hh], has, ?_⟩
  obtain ⟨_, _, linked, _⟩ := valid.2.2.2
  apply linked (r.unit.header.id, ref)
  simp only [Info.Catalog.references, List.mem_flatMap, List.mem_filterMap]
  exact ⟨r.unit, List.mem_map.mpr ⟨r, hm, rfl⟩, _, hview, a, has, by simp [hr]⟩

end Silmaril.Proofs.Dwarf.Package.Catalog
