module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Scalar

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.Relational.ForeignKey (Relation)

variable {V A E : Type} {model : ValueModel V A} {sem : TableSemantics V A E}
variable {child parent : TableSchema A E}

private theorem findAll (schema : TableSchema A E) (names : List String) (cols : List schema.Index) :
    names.mapM schema.findColumn = some cols ↔ cols.map schema.name = names := by
  induction names generalizing cols with
  | nil => cases cols <;> simp
  | cons n ns ih =>
    cases cols <;> simp [List.mapM_cons, Option.bind_eq_some_iff, ih]

theorem resolve_iff {I : Type} (fk : Declaration I) (schema : TableSchema A E)
    (indices : List (IndexDecl E)) (pairs : List (I × schema.Index)) :
    resolve fk schema indices = some pairs ↔
      ∃ cols, Target fk schema indices cols ∧ cols.Nodup ∧
        fk.child.columns.length = cols.length ∧ fk.child.columns.zip cols = pairs := by
  cases eq : fk.parentColumns <;>
    simp [resolve, Target, eq, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      guard, findAll, and_assoc]

theorem catalog_holds_iff (db : PackedDatabase model sem)
    (cs : CheckedTable model sem child) (ps : CheckedTable model sem parent)
    (key : ForeignKey child.Index) (pairs : List (child.Index × parent.Index))
    (present : db key.parentTable = some ⟨parent, ps⟩)
    (resolved : key.resolveParent parent = some pairs) :
    key.holds db cs = true ↔ (relation model sem pairs).Holds cs.rows ps.rows := by
  unfold ForeignKey.holds
  rw [present]
  simp only [resolved]
  change cs.rows.all ((relation model sem pairs).ok ps.rows) = true ↔ _
  simp [Relation.Holds, Relation.ok_iff]

theorem diagnostics_empty_iff (snap : Snapshot model sem) (indices : List String) (name : String)
    (cs : CheckedTable model sem child) (ps : CheckedTable model sem parent)
    (fk : Declaration child.Index) (id : Nat) (pairs : List (child.Index × parent.Index))
    (present : snap.tables fk.parentTable = some ⟨parent, ps⟩)
    (resolved : resolve fk parent (indices.filterMap snap.objects.indices) = some pairs) :
    diagnostics model sem snap indices name cs fk id = some [] ↔
      (relation model sem pairs).Holds cs.rows ps.rows := by
  simp [diagnostics, present, resolved, ← Relation.count_zero_iff, Relation.count]

theorem checkedCount_zero_iff {c p : TableSchema Affinity E}
    (sql : TableSemantics SqlValue Affinity E) (pairs : List (c.Index × p.Index))
    (cs : List (TableRow ValueModel.sqlValue c)) (ps : List (TableRow ValueModel.sqlValue p)) :
    checkedCount sql pairs cs ps = some 0 ↔ comparisonsAgree sql pairs cs ps = true ∧
      (relation ValueModel.sqlValue sql pairs).Holds cs ps := by
  simp [checkedCount, Relation.count_zero_iff]

theorem active_comparison {c p : TableSchema Affinity E}
    (sql : TableSemantics SqlValue Affinity E) (pairs : List (c.Index × p.Index))
    (cs : List (TableRow ValueModel.sqlValue c)) (ps : List (TableRow ValueModel.sqlValue p))
    (agree : comparisonsAgree sql pairs cs ps = true)
    {x y k} (hx : x ∈ cs) (hy : y ∈ ps) (hk : k ∈ pairs)
    (required : ¬(relation ValueModel.sqlValue sql pairs).Exempt x)
    (nonNull : ∀ j ∈ pairs, ValueModel.sqlValue.isNull (y.get j.2) = false) :
    compareChild (p.kind k.2) (p.column k.2).collation (x.get k.1) (y.get k.2) =
      some ((relation ValueModel.sqlValue sql pairs).equal x y k) := by
  simp only [comparisonsAgree, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    beq_iff_eq] at agree
  rcases agree x hx with ex | hp
  · exact (required ex).elim
  rcases hp y hy with ⟨j, hj, null⟩ | result
  · simp [relation, nonNull j hj] at null
  · exact result k hk

end Silmaril.Proofs.SQLite.Relational.ForeignKey
