module

public import Silmaril.Semantics.Relational.ForeignKey.Incremental.Thms
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Statement.Thms

public section

namespace Silmaril.SQLite.Relational.ForeignKey

open Silmaril.Relational.ForeignKey (Edge Plan Valid total)

/-- A typed plan for the completed candidate supplies the exact events.
A refused plan construction is outside this theorem. Only a successful
statement has a successor on which to test the commit gate. -/
theorem statement_of_plan {DB : Type} {edges : List (Edge DB)} {s : Connection DB} {b : DB}
    (plan : Plan s.current.db b edges)
    (on : s.enabled = true) (openTx : s.tx.isSome = true) (mode : s.force = false)
    (tracked : Tracks edges s.current.counters s.current.db)
    (initial : Valid (immediateEdges edges) s.current.db) :
    ((s.statement b plan.events).isSome = true ↔ Valid (immediateEdges edges) b) ∧
    ∀ t, s.statement b plan.events = some t →
      (t.current.db = b ∧ t.tx = s.tx ∧ t.current.counters.pending = total (deferredEdges edges) b) ∧
      (t.commit.isSome = true ↔ Valid (deferredEdges edges) b) :=
  ⟨statement_iff_immediate_valid edges on openTx mode tracked initial plan.events_eq,
   fun _ ok => ⟨statement_deferred_recount edges on openTx mode tracked initial plan.events_eq ok,
     statement_commit_iff_deferred_valid edges on openTx mode tracked initial plan.events_eq ok⟩⟩

end Silmaril.SQLite.Relational.ForeignKey
