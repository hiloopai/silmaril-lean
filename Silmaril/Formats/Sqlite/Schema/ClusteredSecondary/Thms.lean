module

public import Silmaril.Formats.Sqlite.Schema.ClusteredSecondary.Defs
public import Silmaril.Formats.Sqlite.Schema.Clustered.Thms
public import Silmaril.Semantics.SQLite.Relational.Schema.SecondaryLocator.Thms

public section
namespace Silmaril.Formats.Sqlite.Schema.ClusteredSecondary

open Silmaril.SQLite.Relational.Resolved
open BTree.Wire.Tree (assembleImage Limits)
variable {file : Bytes} {limits : Limits} {s : Integrity.WholeImage.Snapshot file limits}

theorem TreeAt.read (t : TreeAt s) :
    assembleImage s.free.image t.root.toInt.toNat limits = .ok t.tree.assembly :=
  t.rooted.2 ▸ t.tree.read

theorem Owner.singleton_rows (b : Clustered.Binding s) :
    (Owner.ofSingleton b).rows? = b.rows? := rfl

theorem Owner.rows_iff (o : Owner s) (rows : List Clustered.Row) :
    o.rows? = some rows ↔
      List.Forall₂ (fun e r => Clustered.row? e = some r) o.primary.tree.assembly.entries rows :=
  List.mapM_eq_some_iff_forall₂

variable (b : Binding s)

/-- The complete page-1 catalog and both reads on its parsed image. -/
theorem Binding.catalog :
    Integrity.WholeImage.tableCells? s.forest.schema.assembly =
      some [b.owner.primary.cell, b.secondary.cell] ∧
    b.owner.primary.cell.record = b.owner.names.record b.owner.primary.root ∧
    b.secondary.cell.record = b.spec.record b.owner.names b.secondary.root ∧
    assembleImage s.free.image b.owner.primary.root.toInt.toNat limits =
      .ok b.owner.primary.tree.assembly ∧
    assembleImage s.free.image b.secondary.root.toInt.toNat limits =
      .ok b.secondary.tree.assembly := by
  refine ⟨?_, b.owner.declaration, b.declaration, b.owner.primary.read, b.secondary.read⟩
  simpa [b.objects] using s.forest.complete

theorem Binding.wf : (b.spec.table b.owner.names).WF := by
  have h := b.owner.names.wf b.owner.valid
  exact ⟨h.names, h.types, h.supplied, h.ranked, .clustered _ (fun _ _ => rfl)⟩

theorem Binding.entries :
    (b.spec.table b.owner.names).entries =
      [⟨.table .index, b.owner.names.owner, b.owner.names.owner⟩,
       ⟨.createdIndex, b.spec.name, b.owner.names.owner⟩] := rfl

theorem Binding.selected :
    SecondaryLocator.plan? (b.spec.table b.owner.names) (0 : Fin 1) = some b.plan :=
  b.plan.selected

/-- Ordered prefix, complete suffix with effective metadata, and logical PK slots. -/
theorem Secondary.layout (x : Secondary) (n : Clustered.Names) :
    (x.plan n).key = x.shape.key ∧
    (x.plan n).aux = (match x.shape with | .ab => [] | .va => [Clustered.primary.first]) ∧
    List.ofFn (fun j => ((x.plan n).slot j).val) =
      (match x.shape with | .ab => [1, 0] | .va => [2, 1]) := by
  rcases x with ⟨_, _ | _⟩ <;> exact ⟨rfl, rfl, rfl⟩

theorem Binding.project_eq (r : Clustered.Row) :
    b.project r = match b.spec.shape with
      | .ab => [.integer r.a, .integer r.b]
      | .va => [r.tail, .integer r.a, .integer r.b] := by
  unfold Binding.project Binding.plan
  generalize b.spec = x
  rcases x with ⟨_, _ | _⟩ <;> rfl

/-- Only a row projection gives this correspondence. No membership premise
is inferred from successful decoding, width, or catalog binding. -/
theorem Binding.recover_pk (values : List Value) (r : Clustered.Row)
    (h : values = b.project r) :
    b.plan.gather? values = Clustered.projection.primaryKeyTuple? r.physical := by
  subst values
  exact b.plan.recover_pk (fun i => r.declared.get i)

end Silmaril.Formats.Sqlite.Schema.ClusteredSecondary
