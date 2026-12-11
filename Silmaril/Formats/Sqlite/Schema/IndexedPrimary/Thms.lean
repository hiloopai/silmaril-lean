module

public import Silmaril.Formats.Sqlite.Schema.IndexedPrimary.Defs
public import Silmaril.Formats.Sqlite.Schema.PrimaryRoles.Thms
import Silmaril.Proofs.Formats.Sqlite.Schema.IndexedPrimary

public section
namespace Silmaril.Formats.Sqlite.Schema.IndexedPrimary

open Silmaril.SQLite.Relational.Resolved
open Integrity (Key Row Scalar SchemaRow expectedEntry keyOf uniqueKey)
open Integrity.WholeImage (Snapshot indexKey?)

/-- The scalar comparator reverses exactly at DESC integer positions. -/
theorem orient_lt (d : Direction) (a b : Int) :
    orient d a < orient d b ↔ (if d = .desc then b < a else a < b) := by
  cases d <;> simp [orient]

theorem orderKey_suffix (ds : List Direction) (k : Key) (id : Scalar) (hw : k.length = ds.length) :
    orderKey ds (k ++ [id]) = List.zipWith orient ds k ++ [id] :=
  Proofs.Formats.Sqlite.Schema.IndexedPrimary.orderKey_suffix ds k id hw

theorem agrees_iff (dirs : List Direction) (expected actual : List Key) :
    agrees dirs expected actual = true ↔ Valid dirs expected actual :=
  Proofs.Formats.Sqlite.Schema.IndexedPrimary.agrees_iff dirs expected actual

variable {file : Bytes} {limits : BTree.Wire.Tree.Limits} {s : Snapshot file limits}
  {row : SchemaRow} {cols : InlinePrimary.Columns} {c : PrimaryDeclaration.Clause cols.length}
  {r : PrimaryDeclaration.Resolution s.free.image.header.schemaFormat row.name cols c}
  {b : PrimaryRoles.Binding s row r}

theorem check_iff :
    check b = .ok true ↔
      ∃ x, inspect b = .ok x ∧ Valid (directions r.key) x.expected x.actual :=
  Proofs.Formats.Sqlite.Schema.IndexedPrimary.check_iff

namespace Decoded
variable (x : Decoded b)

include x in
theorem indexed : r.layout = .rowid (some ⟨0, r.key⟩) :=
  Proofs.Formats.Sqlite.Schema.IndexedPrimary.indexed x

/-- All index entries, including interior ones, in their original order. -/
theorem traversal :
    List.Forall₂ (fun e k => indexKey? (decoderSpec r) e = some k) x.index.2.assembly.entries x.actual :=
  List.mapM_eq_some_iff_forall₂.mp x.entries

theorem projection :
    List.Forall₂ (fun t k => expectedEntry (decoderSpec r).columns t = some k) x.rows x.expected :=
  List.mapM_eq_some_iff_forall₂.mp x.projected

variable (v : Valid (directions r.key) x.expected x.actual)

include v in
theorem counts : x.index.2.assembly.entries.length = x.rows.length :=
  x.traversal.length_eq.trans (v.covers.length_eq.trans x.projection.length_eq.symm)

include v in
theorem for_entry {k : Key} (hk : k ∈ x.actual) :
    ∃! t, t ∈ x.rows ∧ expectedEntry (decoderSpec r).columns t = some k :=
  Proofs.Formats.Sqlite.Schema.IndexedPrimary.for_entry x v hk

include v in
theorem record_owner {e : BTree.Wire.Tree.Entry} (he : e ∈ x.index.2.assembly.entries) :
    ∃ k, Integrity.WholeImage.indexKey? (decoderSpec r) e = some k ∧
      ∃! t, t ∈ x.rows ∧ expectedEntry (decoderSpec r).columns t = some k :=
  Proofs.Formats.Sqlite.Schema.IndexedPrimary.record_owner x v he

include v in
/-- No row is exempt from uniqueness. Its full signed-rowid entry occurs once. -/
theorem for_owner {t : Row} (ht : t ∈ x.rows) :
    ∃ k, keyOf (decoderSpec r).columns t = some k ∧ uniqueKey (decoderSpec r).columns t = some k ∧
      k.length = (directions r.key).length ∧
      x.actual.count (k ++ [(t.rowid.toInt : Scalar)]) = 1 :=
  Proofs.Formats.Sqlite.Schema.IndexedPrimary.for_owner x v ht

include v in
theorem unique_keys : (x.rows.map (keyOf (decoderSpec r).columns)).Nodup :=
  Proofs.Formats.Sqlite.Schema.IndexedPrimary.unique_keys x v

end Decoded
end Silmaril.Formats.Sqlite.Schema.IndexedPrimary
