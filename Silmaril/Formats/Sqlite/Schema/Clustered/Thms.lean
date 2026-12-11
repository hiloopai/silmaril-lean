module

public import Silmaril.Formats.Sqlite.Schema.Clustered.Defs
public import Silmaril.Formats.Sqlite.Integrity.WholeImage.Thms
import Silmaril.Proofs.Formats.Sqlite.Schema.Clustered

public section
namespace Silmaril.Formats.Sqlite.Schema.Clustered

open BTree.Wire.Tree (Limits Entry)
variable {file : Bytes} {limits : Limits} {s : Integrity.WholeImage.Snapshot file limits}

theorem Names.wf {n : Names} (h : n.Valid) : n.table.WF :=
  Proofs.Formats.Sqlite.Schema.Clustered.wf h

theorem Names.layout (n : Names) :
    n.table.primaryKey? = some primary ∧
    primary.positions.columns.map (fun i => (n.table.column i).name) = [n.b, n.a] ∧
    n.table.entries = [⟨.table .index, n.owner, n.owner⟩] := ⟨rfl, rfl, rfl⟩

/-- Page 1 supplies the entire declaration. The only assembly is read
from its signed root on this snapshot's parsed image. -/
theorem Binding.catalog (b : Binding s) :
    Integrity.WholeImage.tableCells? s.forest.schema.assembly = some [b.cell] ∧
    b.cell.record = b.names.record b.root ∧
    BTree.Wire.Tree.assembleImage s.free.image b.root.toInt.toNat limits = .ok b.tree.assembly := by
  refine ⟨?_, b.declaration, b.rooted.2 ▸ b.tree.read⟩
  simpa [b.sole] using s.forest.complete

theorem projection_slots :
    projection.physicalToDeclared = [2, 0, 1] ∧
    projection.primaryKeyDeclared = [2, 0] ∧ projection.primaryKeyPhysical = [0, 1] :=
  ⟨rfl, rfl, rfl⟩

/-- Both directions have exact width. The key uses only the first two
physical slots, equivalently the two resolved declared positions. -/
theorem Row.reconstruction (r : Row) :
    projection.physicalToDeclared.mapM (fun i => r.declared[i]?) = some r.physical ∧
    [1, 2, 0].mapM (fun (i : Nat) => r.physical[i]?) = some r.declared ∧
    projection.primaryKeyTuple? r.physical =
      projection.primaryKeyDeclared.mapM (fun i => r.declared[i]?) ∧
    (projection.primaryKeyTuple? r.physical).bind Integrity.entryOf = some r.key :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem restore_iff (xs : List Value) (r : Row) :
    restore? xs = some r ↔ xs = r.physical :=
  Proofs.Formats.Sqlite.Schema.Clustered.restore_iff xs r

theorem row_iff (entry : Entry) (r : Row) :
    row? entry = some r ↔ ∃ raw values,
      entry = .indexRecord raw ∧ Record.decode? .utf8 (Bytes.ofList raw) = some values ∧
      values.toList = r.physical :=
  Proofs.Formats.Sqlite.Schema.Clustered.row_iff entry r

/-- Successful projection preserves every entry and its position.
Ordering and uniqueness are deliberately absent from this equivalence. -/
theorem Binding.rows_iff (b : Binding s) (rows : List Row) :
    b.rows? = some rows ↔ List.Forall₂ (fun e r => row? e = some r) b.tree.assembly.entries rows :=
  List.mapM_eq_some_iff_forall₂

theorem Row.key_lt (r t : Row) :
    r.key < t.key ↔ r.b.toInt < t.b.toInt ∨
      (r.b.toInt = t.b.toInt ∧ r.a.toInt < t.a.toInt) := by
  simp [Row.key, List.cons_lt_cons_iff]

theorem Row.key_eq (r t : Row) :
    r.key = t.key ↔ r.b.toInt = t.b.toInt ∧ r.a.toInt = t.a.toInt := by
  simp [Row.key]

theorem strict_iff (rows : List Row) :
    (rows.map Row.key).Pairwise (· < ·) ↔ OrderedKeys rows ∧ UniqueKeys rows :=
  Proofs.Formats.Sqlite.Schema.Clustered.strict_iff rows

end Silmaril.Formats.Sqlite.Schema.Clustered
