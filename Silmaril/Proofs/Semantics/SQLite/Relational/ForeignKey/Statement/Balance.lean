module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Statement.Defs
import Silmaril.Semantics.SQLite.Relational.ForeignKey.Thms

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.Statement

open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.Relational.ForeignKey (Change Edge Valid changes total total_zero_iff)

variable {DB : Type} (edges : List (Edge DB))

private theorem partition (d : DB) :
    total edges d = total (immediateEdges edges) d + total (deferredEdges edges) d := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    cases h : e.deferred <;> simp [immediateEdges, deferredEdges, total, h] at * <;> omega

/-- Signed immediate change is the difference between the two immediate recounts.
This identity also holds when the initial edges have violations. -/
private theorem immediate_balance (a b : DB) (k : Counters) :
    let next := (changes edges a b).foldl (Counters.add false) k
    next.immediate + total (immediateEdges edges) a =
      k.immediate + total (immediateEdges edges) b := by
  induction edges generalizing k with
  | nil => rfl
  | cons e es ih =>
    let k' := k.add false ⟨e.deferred, (e.count b : Int) - e.count a⟩
    have tail := ih k'
    change let next := (changes es a b).foldl (Counters.add false) k'
           next.immediate + total (immediateEdges (e :: es)) a =
             k.immediate + total (immediateEdges (e :: es)) b
    cases h : e.deferred <;>
      simp [immediateEdges, total, k', Counters.add, h] at tail ⊢ <;> omega

variable {s t : Connection DB} {b : DB} {events : List Change}

theorem statement_iff_immediate_valid
    (on : s.enabled = true) (openTx : s.tx.isSome = true) (mode : s.force = false)
    (tracked : Tracks edges s.current.counters s.current.db)
    (initial : Valid (immediateEdges edges) s.current.db)
    (exactEvents : events = changes edges s.current.db b) :
    (s.statement b events).isSome = true ↔ Valid (immediateEdges edges) b := by
  have h := immediate_balance edges s.current.db b s.current.counters
  rw [← exactEvents, (total_zero_iff _ _).mpr initial, tracked.1] at h
  have recount : (events.foldl (Counters.add false) s.current.counters).immediate =
      total (immediateEdges edges) b := by simpa using h
  rw [← total_zero_iff]
  by_cases zero : total (immediateEdges edges) b = 0 <;>
    simp [Connection.statement, account, on, mode, openTx, recount, zero]

theorem statement_deferred_recount
    (on : s.enabled = true) (openTx : s.tx.isSome = true) (mode : s.force = false)
    (tracked : Tracks edges s.current.counters s.current.db)
    (initial : Valid (immediateEdges edges) s.current.db)
    (exactEvents : events = changes edges s.current.db b)
    (accepted : s.statement b events = some t) :
    t.current.db = b ∧ t.tx = s.tx ∧
      t.current.counters.pending = total (deferredEdges edges) b := by
  have valid := (statement_iff_immediate_valid edges on openTx mode tracked initial exactEvents).mp
    (by simp [accepted])
  have next := statement_tracks edges on tracked (exactEvents ▸ accepted)
  have same : t.current.db = b ∧ t.tx = s.tx := by
    simp [Connection.statement, openTx, Option.bind_eq_some_iff] at accepted
    obtain ⟨_, _, rfl⟩ := accepted
    exact ⟨rfl, rfl⟩
  refine ⟨same.1, same.2, ?_⟩
  rw [next.2, same.1, partition edges, (total_zero_iff _ _).mpr valid, Nat.zero_add]

end Silmaril.Proofs.SQLite.Relational.ForeignKey.Statement
