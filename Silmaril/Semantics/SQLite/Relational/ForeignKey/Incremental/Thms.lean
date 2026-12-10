module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Incremental.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.Incremental.Scans

public section

namespace Silmaril.SQLite.Relational.ForeignKey

open Silmaril.Relational.ForeignKey (Exclusive Edge Valid)

variable {V A E DB Op : Type} {model : ValueModel V A} {sem : TableSemantics V A E}
variable {child parent : TableSchema A E}

theorem exclusive_of_unique (pairs : List (child.Index × parent.Index))
    (key : Key parent.Index) (covered : ∀ i ∈ key.columns, ∃ j, (j, i) ∈ pairs)
    (coherent : Coherent model sem parent key)
    (cs : List (TableRow model child)) (ps : List (TableRow model parent)) (p : TableRow model parent)
    (unique : ∀ q ∈ ps, parent.keyConflict model sem key p q = false) :
    Exclusive (relation model sem pairs) cs ps p :=
  Proofs.SQLite.Relational.ForeignKey.exclusive_of_unique pairs key covered coherent cs ps p unique

theorem exclusive_of_valid (pairs : List (child.Index × parent.Index))
    (key : Key parent.Index) (covered : ∀ i ∈ key.columns, ∃ j, (j, i) ∈ pairs)
    (declared : parent.primaryKey = some key ∨ key ∈ parent.uniqueKeys)
    (coherent : Coherent model sem parent key)
    (cs : List (TableRow model child)) (ps : List (TableRow model parent)) (p : TableRow model parent)
    (valid : parent.TableValid model sem (p :: ps)) :
    Exclusive (relation model sem pairs) cs ps p :=
  Proofs.SQLite.Relational.ForeignKey.exclusive_of_valid pairs key covered declared coherent cs ps p valid

theorem localWrites_refine {edges : List (Edge DB)}
    {editor : Bool → Bool → DB → Op → Option (DB × List Op)} {depth : Nat}
    {s t : Connection DB} (h : LocalWrites edges editor depth s t) :
    Writes edges editor depth s t :=
  Proofs.SQLite.Relational.ForeignKey.localWrites_refine h

/-- The commit theorem for the incremental event producer. There is no
hypothesis equating events with recounts. -/
theorem localWrites_commit_valid {edges : List (Edge DB)}
    {editor : Bool → Bool → DB → Op → Option (DB × List Op)} {depth : Nat}
    {s t u : Connection DB} (initial : Tracks edges s.current.counters s.current.db)
    (writes : LocalWrites edges editor depth s t) (accepted : t.commit = some u) :
    Valid edges u.current.db :=
  writes_commit_valid edges initial (localWrites_refine writes) accepted

end Silmaril.SQLite.Relational.ForeignKey
