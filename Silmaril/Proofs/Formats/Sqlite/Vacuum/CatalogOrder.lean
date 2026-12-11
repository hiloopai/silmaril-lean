module

public import Silmaril.Formats.Sqlite.Vacuum.CatalogOrder.Defs
import Silmaril.Formats.Sqlite.Vacuum.ResolvedPlan.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Vacuum.CatalogOrder

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Vacuum
open Silmaril.Formats.Sqlite.Vacuum.CatalogOrder
open ResolvedPlan (Metadata Verified)
variable {source output : Bytes} {input obs : Metadata} {limits : BTree.Wire.Tree.Limits}
  {v before : Verified source input limits} {into? : Option String}

theorem binding (h : Profile v) (i : Nat) (hs : i < (slots v).length)
    (hp : i < v.snapshot.forest.objects.length) (he : i < v.plan.entries.length) :
    let s := (slots v)[i]
    let p := v.snapshot.forest.objects[i]
    let e := v.plan.entries[i]
    Integrity.Resolved.Matches v.plan.schema p e ∧ p.1.rowid = some s.key ∧
    s.root = p.2.assembly.root ∧ s.identity =
      ⟨e.object.row.type, e.object.row.name, e.object.row.tableName, e.object.row.sql,
        e.object.definition, columns e, WholePlan.contents p.2.assembly⟩ := by
  have hm := (List.forall₂_iff_get.mp v.plan.coverage).2 i hp he
  have hk := List.getElem_of_eq h.2.2.1 (i := i) (by simpa using hs)
  simp only [List.getElem_map] at hk
  refine ⟨hm, hk.symm, ?_⟩
  simp only [slots, List.getElem_zipWith]
  exact ⟨hm.2.2.1.symm, trivial⟩

theorem projections (c : Candidate before output obs into?) :
    c.pairs.map Prod.fst = grouped (slots before) ∧ c.pairs.map Prod.snd = slots c.after := by
  have len := congrArg List.length c.ordered
  simp only [List.length_map] at len
  exact ⟨List.map_fst_zip len.ge, List.map_snd_zip len.le⟩

theorem keys (c : Candidate before output obs into?) :
    (c.keyMap.map Prod.fst).Perm dense ∧ c.keyMap.map Prod.snd = dense := by
  obtain ⟨ha, hb⟩ := projections c
  have perm : (grouped (slots before)).Perm (slots before) := List.filter_append_perm _ _
  have left := (perm.map Slot.signed).trans (List.Perm.of_eq c.old.2.1)
  rw [← ha] at left
  have right := c.fresh.2.1
  rw [← hb] at right
  simpa [Candidate.keyMap, List.map_map, Function.comp_def] using And.intro left right

private theorem lookup_mem (xs : List Slot) (x : Slot)
    (hn : (xs.map Slot.signed).Nodup) (hx : x ∈ xs) : lookup xs x.signed = some x := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hx with rfl | hm
    · simp [lookup]
    · have ne : a.signed ≠ x.signed := fun h => ha (h ▸ List.mem_map_of_mem hm)
      simpa [lookup, ne] using ih ht hm

theorem position (c : Candidate before output obs into?) (i : Nat) (hi : i < c.pairs.length) :
    let (a, b) := c.pairs[i]
    (grouped (slots before))[i]? = some a ∧ (slots c.after)[i]? = some b ∧
    b.signed = (i : Int) + 1 ∧ a.identity = b.identity ∧
    lookup (slots before) a.signed = some a ∧ lookup (slots c.after) b.signed = some b := by
  obtain ⟨ha, hb⟩ := projections c
  have h₁ : i < (grouped (slots before)).length := by simpa [← ha] using hi
  have h₂ : i < (slots c.after).length := by simpa [← hb] using hi
  have hv := List.getElem_of_eq c.ordered (i := i) (by simpa using h₂)
  have hk := List.getElem_of_eq c.fresh.2.1 (i := i) (by simpa using h₂)
  simp only [dense, List.getElem_map, List.getElem_range] at hk
  simp only [List.getElem_map] at hv
  have perm : (grouped (slots before)).Perm (slots before) := List.filter_append_perm _ _
  have nd : dense.Nodup := by decide
  simp only [Candidate.pairs, List.getElem_zip]
  exact ⟨List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, hk, hv.symm,
    lookup_mem _ _ (c.old.2.1.symm ▸ nd) (perm.mem_iff.mp (List.getElem_mem h₁)),
    lookup_mem _ _ (c.fresh.2.1.symm ▸ nd) (List.getElem_mem h₂)⟩

theorem raw_at (c : Candidate before output obs into?) (i : Nat) (hi : i < c.pairs.length) :
    let (a, b) := c.pairs[i]
    a.raw ∈ before.db.observation.objects ∧
    c.after.db.observation.objects[i]? = some { a.raw with rowid := b.key } := by
  obtain ⟨_, hb, _, he, ha, _⟩ := position c i hi
  rw [← c.old.2.2.2.1, ← c.fresh.2.2.2.1]
  refine ⟨List.mem_map_of_mem (List.mem_of_find?_eq_some ha), ?_⟩
  simp only [List.getElem?_map, hb, Option.map_some, Slot.raw, he]

private theorem declarations (v : Verified source input limits) :
    ((slots v).map Slot.identity).map (fun a => (a.sql, a.definition)) = v.declarations := by
  unfold slots Verified.declarations
  apply List.ext_getElem
  · simp [v.plan.coverage.length_eq]
  · intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_zipWith]

theorem interpretation (c : Candidate before output obs into?) (sql : String) (d : Integrity.Definition) :
    c.after.plan.schema.interp sql = some d ↔ before.plan.schema.interp sql = some d := by
  have perm : (grouped (slots before)).Perm (slots before) := List.filter_append_perm _ _
  have h := (perm.map Slot.identity).map fun a => (a.sql, a.definition)
  rw [← c.ordered, declarations, declarations] at h
  rw [c.after.interprets, before.interprets, h.mem_iff]

theorem mapped (c : Candidate before output obs into?) :
    Integrity.PointerMap.Agrees c.after.snapshot.free.image c.after.snapshot.claims
      (Integrity.WholeImage.edgesOf c.after.snapshot.forest.trees) := by
  apply c.after.snapshot.mapped
  have same := Option.some.inj (c.after.snapshot.parsed.symm.trans c.after.parsed)
  rw [same]
  have hm := c.targetMode
  cases h : c.after.db.image.header.autoVacuum
  · simp [WholePlan.modeOf, h] at hm
  · rfl

end Silmaril.Proofs.Formats.Sqlite.Vacuum.CatalogOrder
