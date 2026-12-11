module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Statement.Defs
public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Thms
import Silmaril.Proofs.Semantics.SQLite.Relational.ForeignKey.Statement.Balance

/-! Statement acceptance for an arbitrary fixed list of resolved edges.
The caller supplies a completed candidate and certifies its signed events. -/

public section

namespace Silmaril.SQLite.Relational.ForeignKey

open Silmaril.Relational.ForeignKey (Change Edge Valid changes total total_zero_iff)

variable {DB : Type} (edges : List (Edge DB))
    {s t : Connection DB} {b : DB} {events : List Change}

/-- An open, enabled, unforced statement can finish exactly when all
immediate edges hold in the candidate. Deferred violations may remain. -/
theorem statement_iff_immediate_valid
    (on : s.enabled = true) (openTx : s.tx.isSome = true) (mode : s.force = false)
    (tracked : Tracks edges s.current.counters s.current.db)
    (initial : Valid (immediateEdges edges) s.current.db)
    (exactEvents : events = changes edges s.current.db b) :
    (s.statement b events).isSome = true ↔ Valid (immediateEdges edges) b :=
  Proofs.SQLite.Relational.ForeignKey.Statement.statement_iff_immediate_valid
    edges on openTx mode tracked initial exactEvents

/-- Success installs the candidate in the same transaction. The sum of
the two pending counters equals the declared-deferred recount. -/
theorem statement_deferred_recount
    (on : s.enabled = true) (openTx : s.tx.isSome = true) (mode : s.force = false)
    (tracked : Tracks edges s.current.counters s.current.db)
    (initial : Valid (immediateEdges edges) s.current.db)
    (exactEvents : events = changes edges s.current.db b)
    (accepted : s.statement b events = some t) :
    t.current.db = b ∧ t.tx = s.tx ∧
      t.current.counters.pending = total (deferredEdges edges) b :=
  Proofs.SQLite.Relational.ForeignKey.Statement.statement_deferred_recount
    edges on openTx mode tracked initial exactEvents accepted

/-- The commit gate on the accepted successor checks the remaining edges. -/
theorem statement_commit_iff_deferred_valid
    (on : s.enabled = true) (openTx : s.tx.isSome = true) (mode : s.force = false)
    (tracked : Tracks edges s.current.counters s.current.db)
    (initial : Valid (immediateEdges edges) s.current.db)
    (exactEvents : events = changes edges s.current.db b)
    (accepted : s.statement b events = some t) :
    t.commit.isSome = true ↔ Valid (deferredEdges edges) b := by
  obtain ⟨_, tx, pending⟩ :=
    statement_deferred_recount edges on openTx mode tracked initial exactEvents accepted
  simp [Connection.commit, tx, openTx, pending, ← total_zero_iff]

end Silmaril.SQLite.Relational.ForeignKey
