module

public import Silmaril.Semantics.Relational.ForeignKey.Incremental.Thms
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Thms

/-! SQLite assumptions for parent scans and traces using local FK deltas. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.ForeignKey

open Silmaril.Relational.ForeignKey (Edge Plan)

variable {V A E DB Op : Type}

/-- A child value cannot compare equal to two distinct non-NULL parent
values under the UNIQUE key comparison. This law is an adapter obligation. -/
def Coherent (model : ValueModel V A) (sem : TableSemantics V A E)
    (parent : TableSchema A E) (key : Key parent.Index) : Prop :=
  ∀ i ∈ key.columns, ∀ c p q : V,
    model.isNull c = false → model.isNull p = false → model.isNull q = false →
    sem.foreignEqual (parent.kind i) (parent.column i).collation c p = true →
    sem.foreignEqual (parent.kind i) (parent.column i).collation c q = true →
    sem.keyEqual (parent.kind i) (parent.column i).collation p q = true

/-- Accepted edits with certificates for the actual before/after projections.
No recount is used to produce an event. -/
inductive LocalWrites (edges : List (Edge DB))
    (editor : Bool → Bool → DB → Op → Option (DB × List Op)) (depth : Nat) :
    Connection DB → Connection DB → Prop
  | nil (s) : LocalWrites edges editor depth s s
  | step {s t u op db} (previous : LocalWrites edges editor depth s t)
      (on : t.enabled = true)
      (edited : runEdits (editor t.enabled t.force) depth t.current.db op = some db)
      (plan : Plan t.current.db db edges)
      (accepted : t.statement db plan.events = some u) :
      LocalWrites edges editor depth s u

end Silmaril.SQLite.Relational.ForeignKey
