module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Scalar
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.Balance
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.Correspondence

/-! Snapshot correspondence and conditional enforcement on a fixed catalog. -/

public section

namespace Silmaril.SQLite.Relational.ForeignKey

open Silmaril.Relational.ForeignKey (Edge changes total Valid total_zero_iff)

variable {V A E : Type} {model : ValueModel V A} {sem : TableSemantics V A E}
variable {child parent : TableSchema A E}

theorem resolve_iff {I : Type} (fk : Declaration I) (schema : TableSchema A E)
    (indices : List (IndexDecl E)) (pairs : List (I × schema.Index)) :
    resolve fk schema indices = some pairs ↔
      ∃ cols, Target fk schema indices cols ∧ cols.Nodup ∧
        fk.child.columns.length = cols.length ∧ fk.child.columns.zip cols = pairs :=
  Proofs.SQLite.Relational.ForeignKey.resolve_iff fk schema indices pairs

theorem absent_not_wellFormed {I : Type} (catalog : Catalog A E) (fk : Declaration I)
    (absent : catalog.tables fk.parentTable = none) : ¬WellFormed catalog fk := by
  simp [WellFormed, absent]

theorem active_comparison {c p : TableSchema Affinity E}
    (sql : TableSemantics SqlValue Affinity E) (pairs : List (c.Index × p.Index))
    (cs : List (TableRow ValueModel.sqlValue c)) (ps : List (TableRow ValueModel.sqlValue p))
    (agree : comparisonsAgree sql pairs cs ps = true)
    {x y k} (hx : x ∈ cs) (hy : y ∈ ps) (hk : k ∈ pairs)
    (required : ¬(relation ValueModel.sqlValue sql pairs).Exempt x)
    (nonNull : ∀ j ∈ pairs, ValueModel.sqlValue.isNull (y.get j.2) = false) :
    compareChild (p.kind k.2) (p.column k.2).collation (x.get k.1) (y.get k.2) =
      some ((relation ValueModel.sqlValue sql pairs).equal x y k) :=
  Proofs.SQLite.Relational.ForeignKey.active_comparison sql pairs cs ps agree hx hy hk required nonNull

theorem catalog_holds_iff (db : PackedDatabase model sem)
    (cs : CheckedTable model sem child) (ps : CheckedTable model sem parent)
    (key : ForeignKey child.Index) (pairs : List (child.Index × parent.Index))
    (present : db key.parentTable = some ⟨parent, ps⟩)
    (resolved : key.resolveParent parent = some pairs) :
    key.holds db cs = true ↔ (relation model sem pairs).Holds cs.rows ps.rows :=
  Proofs.SQLite.Relational.ForeignKey.catalog_holds_iff db cs ps key pairs present resolved

theorem diagnostics_empty_iff (snap : Snapshot model sem) (indices : List String) (name : String)
    (cs : CheckedTable model sem child) (ps : CheckedTable model sem parent)
    (fk : Declaration child.Index) (id : Nat) (pairs : List (child.Index × parent.Index))
    (present : snap.tables fk.parentTable = some ⟨parent, ps⟩)
    (resolved : resolve fk parent (indices.filterMap snap.objects.indices) = some pairs) :
    diagnostics model sem snap indices name cs fk id = some [] ↔
      (relation model sem pairs).Holds cs.rows ps.rows :=
  Proofs.SQLite.Relational.ForeignKey.diagnostics_empty_iff snap indices name cs ps fk id pairs present resolved

theorem diagnostics_missing_iff (snap : Snapshot model sem) (indices : List String) (name : String)
    (cs : CheckedTable model sem child) (fk : Declaration child.Index) (id : Nat)
    (absent : snap.tables fk.parentTable = none) :
    diagnostics model sem snap indices name cs fk id = some [] ↔
      ∀ c ∈ cs.rows, ∃ i ∈ fk.child.columns, model.isNull (c.get i) = true := by
  simp [diagnostics, absent]

theorem checkedCount_zero_iff {c p : TableSchema Affinity E}
    (sql : TableSemantics SqlValue Affinity E) (pairs : List (c.Index × p.Index))
    (cs : List (TableRow ValueModel.sqlValue c)) (ps : List (TableRow ValueModel.sqlValue p)) :
    checkedCount sql pairs cs ps = some 0 ↔ comparisonsAgree sql pairs cs ps = true ∧
      (relation ValueModel.sqlValue sql pairs).Holds cs ps :=
  Proofs.SQLite.Relational.ForeignKey.checkedCount_zero_iff sql pairs cs ps

theorem null_no_conflict (key : Key parent.Index) (a b : TableRow model parent)
    (i : parent.Index) (col : i ∈ key.columns) (isNull : model.isNull (a.get i) = true) :
    parent.keyConflict model sem key a b = false := by
  simp only [TableSchema.keyConflict, List.all_eq_false]
  exact ⟨i, col, by simp [isNull]⟩

variable {DB : Type} (edges : List (Edge DB))

theorem account_tracks {a b : DB} {k next : Counters} {force : Bool}
    (h : Tracks edges k a) (accepted : account true force k (changes edges a b) = some next) :
    Tracks edges next b :=
  Proofs.SQLite.Relational.ForeignKey.account_tracks edges h accepted

theorem statement_tracks {s t : Connection DB} {b : DB}
    (on : s.enabled = true) (h : Tracks edges s.current.counters s.current.db)
    (accepted : s.statement b (changes edges s.current.db b) = some t) :
    Tracks edges t.current.counters t.current.db :=
  Proofs.SQLite.Relational.ForeignKey.statement_tracks edges on h accepted

theorem commit_valid {s t : Connection DB}
    (h : Tracks edges s.current.counters s.current.db) (accepted : s.commit = some t) :
    Valid edges t.current.db :=
  Proofs.SQLite.Relational.ForeignKey.commit_valid edges h accepted

theorem tracks_initial (d : DB) : Tracks edges {} d ↔ Valid edges d := by
  simp [Tracks, Counters.pending, ← total_zero_iff, eq_comm]
  omega

theorem enforced_tracks {Edit : Type} {edit : Bool → Bool → DB → Edit → Option (DB × List Edit)}
    {depth : Nat} {s t : Connection DB} {op : Edit}
    (on : s.enabled = true) (h : Tracks edges s.current.counters s.current.db)
    (step : Enforced edges edit depth s op t) :
    Tracks edges t.current.counters t.current.db := by
  obtain ⟨_, _, accepted⟩ := step
  exact statement_tracks edges on h accepted

theorem rollbackTo_save (s : Connection DB) (name : String) (t : Transaction DB)
    (openTx : s.tx = some t) :
    (s.save name).rollbackTo name = some (s.save name) := by
  simp [Connection.save, Connection.rollbackTo, openTx]

theorem writes_commit_valid {Edit : Type} {edit : Bool → Bool → DB → Edit → Option (DB × List Edit)}
    {depth : Nat} {s t u : Connection DB}
    (initial : Tracks edges s.current.counters s.current.db)
    (writes : Writes edges edit depth s t) (accepted : t.commit = some u) :
    Valid edges u.current.db :=
  Proofs.SQLite.Relational.ForeignKey.writes_commit_valid edges initial writes accepted

end Silmaril.SQLite.Relational.ForeignKey
