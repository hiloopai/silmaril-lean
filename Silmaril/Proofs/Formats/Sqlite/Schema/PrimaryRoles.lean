module

public import Silmaril.Formats.Sqlite.Schema.PrimaryRoles.Defs
import Silmaril.Formats.Sqlite.Schema.PrimaryDeclaration.Thms
import Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms
import Silmaril.Formats.Sqlite.Integrity.Ownership.Thms

public section
namespace Silmaril.Proofs.Formats.Sqlite.Schema.PrimaryRoles

open Silmaril.Formats Silmaril.Formats.Sqlite Silmaril.Formats.Sqlite.Schema
open Silmaril.Formats.Sqlite.Schema.PrimaryRoles
open Silmaril.SQLite.Relational.Resolved
open Integrity (SchemaRow)
open Integrity.WholeImage (Snapshot)

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Snapshot file limits}
  {row : SchemaRow} {cols : InlinePrimary.Columns} {c : PrimaryDeclaration.Clause cols.length}
  {r : PrimaryDeclaration.Resolution s.free.image.header.schemaFormat row.name cols c}
  (b : Binding s row r) (L : Language)

theorem partition : (b.objects ++ b.remaining).Perm s.forest.objects := by
  have ho := List.filter_append_perm (fun o : Object s => named row.name o.1) s.forest.objects
  have hi := List.filter_append_perm (fun o : Object s => candidate row.name (slot r) o.1)
    (others s row.name)
  rw [b.selected] at ho
  rw [b.candidates] at hi
  exact (hi.cons b.owner).trans ho

theorem coverage : b.objects.Perm s.forest.objects ↔ b.remaining = [] := by
  have h := partition b
  constructor
  · intro hc
    have he := h.length_eq.trans hc.length_eq.symm
    simpa using he
  · intro hc
    simpa [hc] using h

theorem owner_iff {o : Object s} :
    o ∈ s.forest.objects ∧ named row.name o.1 = true ↔ o = b.owner := by
  rw [← List.mem_filter (p := fun x : Object s => named row.name x.1), b.selected, List.mem_singleton]

theorem others_iff {o : Object s} :
    o ∈ others s row.name ↔ o ∈ s.forest.objects ∧ o ≠ b.owner := by
  have h := owner_iff b (o := o)
  simp only [others, List.mem_filter, Bool.not_eq_true']
  grind

private theorem absent {o : Option (Object s)} (m : Matches s row none o) : o = none := by
  cases m; rfl

private theorem present {o : Option (Object s)} {name} (m : Matches s row (some name) o) :
    ∃ i raw, o = some i ∧ IndexAt (s := s) row name i raw := by
  cases m with | present atRoot => exact ⟨_, _, rfl, atRoot⟩

theorem aliased (ht : c.tree = .table) (ha : r.AliasEligible) :
    (r.table L).entries = [⟨.table .table, row.name, row.name⟩] ∧
    b.owner.2.assembly.family = .table ∧ b.companion = none := by
  have hl : r.layout = .alias r.key.first.value .ordinary := (r.alias_iff L).mpr ⟨ht, ha⟩
  have hf := b.kind
  have hm := b.roles
  rw [hl] at hf hm
  exact ⟨(r.alias_key L ht ha).2, hf, absent hm⟩

theorem clustered (ht : c.tree = .index) :
    (r.table L).entries = [⟨.table .index, row.name, row.name⟩] ∧
    b.owner.2.assembly.family = .index ∧ b.companion = none := by
  obtain ⟨hl, _, he⟩ := r.clustered L ht
  change r.layout = _ at hl
  have hf := b.kind
  have hm := b.roles
  rw [hl] at hf hm
  exact ⟨he, hf, absent hm⟩

theorem indexed (ht : c.tree = .table) (ha : ¬ r.AliasEligible) :
    (r.table L).entries = [⟨.table .table, row.name, row.name⟩,
      ⟨.constraintIndex, slot r, row.name⟩] ∧
    b.owner.2.assembly.family = .table ∧
    ∃ i raw, b.companion = some i ∧ IndexAt (s := s) row (slot r) i raw := by
  obtain ⟨hl, _, he⟩ := r.indexed L ht ha
  change r.layout = _ at hl
  have hf := b.kind
  have hm := b.roles
  rw [hl] at hf hm
  exact ⟨he, hf, present hm⟩

private theorem pageClaim {o : Object s} (ho : o ∈ s.forest.objects) {p : Nat}
    (hp : p ∈ o.2.assembly.root :: o.2.assembly.treeClaim.pages) :
    (⟨p, .tree o.2.assembly.root⟩ : Integrity.Ownership.Claim) ∈ s.claims.entries := by
  have hl := o.2.layout
  simp only [Integrity.WholeImage.layoutOk, Bool.and_eq_true, beq_iff_eq] at hl
  have hr : o.2.assembly.treeClaim.root = o.2.assembly.root := hl.1.1.1.1
  have ht : o.2.assembly ∈ s.forest.trees :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨o, ho, rfl⟩)
  have hc : o.2.assembly.treeClaim ∈ s.claims.trees := List.mem_map.mpr ⟨_, ht, rfl⟩
  unfold Integrity.Ownership.Claims.entries
  apply List.mem_append_left
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨_, hc, ?_⟩
  rw [hr]
  exact List.mem_map.mpr ⟨_, hp, rfl⟩

private theorem separate {o : Object s} {name} (m : Matches s row name (some o)) :
    o.2.assembly.root ≠ row.rootPage := by cases m with | present h => exact h.separate

theorem disjoint {i : Object s} (hi : b.companion = some i) {p : Nat}
    (hp : p ∈ b.owner.2.assembly.root :: b.owner.2.assembly.treeClaim.pages) :
    p ∉ i.2.assembly.root :: i.2.assembly.treeClaim.pages := by
  intro hq
  have ho := (partition b).subset
  have h₁ := pageClaim (ho (by simp [Binding.objects])) hp
  have h₂ := pageClaim (ho (by simp [Binding.objects, hi])) hq
  have h := s.owned.owner_unique h₂ h₁ rfl
  have he := Integrity.Ownership.Role.tree.inj (congrArg Integrity.Ownership.Claim.role h)
  exact separate (hi ▸ b.roles) (he.trans b.root)

end Silmaril.Proofs.Formats.Sqlite.Schema.PrimaryRoles
