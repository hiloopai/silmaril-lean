module

public import Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage.Defs
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.ParentKey.Defs

/-! Resolved views of the two literal CREATE statements admitted by the
composite image checker. These views use the checked rows' column functions. -/

@[expose] public section

namespace Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage.ParentKey

open Integrity.WholeImage (Snapshot)
open Silmaril.SQLite.Relational Silmaril.SQLite.Relational.ForeignKey IntegerWrites

abbrev lang : Resolved.Language :=
  ⟨fun _ => Unit, fun _ => [], Unit, fun _ => 0, fun _ => Unit⟩

abbrev constraintIndex : Resolved.ConstraintIndex 2 :=
  ⟨0, ⟨⟨0, "binary", .asc⟩, [⟨1, "binary", .asc⟩]⟩⟩

abbrev table (isParent : Bool) : Resolved.Table lang where
  name := if isParent then "p" else "c"
  mode := .strict
  width := 2
  column := (Composite.schema isParent).column
  source _ := .supplied none
  layout := .rowid none
  uniqueKeys := if isParent then [constraintIndex] else []

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Snapshot file limits}

/-- Both uniqueness claims are local to the exact catalog. The entire candidate
list is a singleton, and the entire forest has just one index object. -/
structure Backing (k : Catalog s) (w : Binding.KeyBinding (table false) (table true)) : Prop where
  child : ForeignKeyImage.Named k.c (table false).name (childSQL k.rev)
  parent : ForeignKeyImage.Named k.p (table true).name parentSQL
  target : (Composite.fk k.rev).parentTable = (table true).name
  binds : Binding.bindWithKey? Composite.child (table false) (table true)
    (Composite.fk k.rev).child (some (Composite.fk k.rev).parentColumns) = some w
  valid : w.Valid (some (Composite.fk k.rev).parentColumns)
  pairs : w.pairs.map (fun x => (x.1, x.2.value)) = Composite.pairs k.rev
  slots : w.order = if k.rev then [1, 0] else [0, 1]
  lookup : ∀ v : Composite.Tuple, w.order.map (fun j => [v.1, v.2][j]?) =
    [some (indexOrder k.rev v).1, some (indexOrder k.rev v).2]
  candidates : Binding.candidates (table true) = [w.key]
  indexes : (table true).indexes = [.unique constraintIndex]
  key : w.key = constraintIndex.key
  descriptor : autoindex = ⟨constraintIndex.name (table true).name, (table true).name,
    w.key.positions.columns.map Fin.val, true⟩
  record : ∃ r : Int64, 1 < r.toInt ∧ r.toInt.toNat = k.idx.2.assembly.root ∧
    k.idx.1.record = [.text "index", .text autoindex.name, .text autoindex.table, .integer r, .null]
  onlyIndex : ∀ obj, (obj ∈ s.forest.objects ∧ obj.2.assembly.family = .index) ↔ obj = k.idx
  parsed : File.parse? file = some s.free.image
  attached : BTree.Wire.Tree.assembleImage s.free.image k.idx.2.assembly.root limits =
    .ok k.idx.2.assembly

end Silmaril.Formats.Sqlite.Schema.CompositeForeignKeyImage.ParentKey
