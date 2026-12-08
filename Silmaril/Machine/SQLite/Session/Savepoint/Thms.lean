module

public import Silmaril.Machine.SQLite.Session.Savepoint.Defs

public section

namespace Silmaril.Machine.SQLite.Session.Savepoint

variable {σ α ε : Type} {s : State σ} {name key : String} {parent : Stack σ}

/-- Newer matches shadow older ones, even with different ASCII case. -/
theorem find_match (p : Option σ) (h : name.toLower = key.toLower) :
    (Stack.named key p parent).find? name = some (key, parent) := by
  simp [Stack.find?, h]

theorem find_skip (p : Option σ) (h : name.toLower ≠ key.toLower) :
    (Stack.named key p parent).find? name = parent.find? name := by
  simp [Stack.find?, h]

/-- The exact post-rollback stack contains the target and its frozen
ancestors, with the pre-savepoint snapshot visible and no descendants. -/
theorem rollbackTo_found (found : s.stack.find? name = some (key, parent)) :
    s.control (.rollbackTo name) =
      .ok (.local ⟨s.committed, .named key parent.pending parent⟩) := by
  simp [State.control, found, Stack.push]

/-- The target remains usable, so another rollback to it is harmless. -/
theorem rollbackTo_repeat (db : σ) (stack : Stack σ) (key : String) :
    let restored : State σ := ⟨db, stack.push key⟩
    restored.control (.rollbackTo key) = .ok (.local restored) := by
  simp [State.control, Stack.find?, Stack.push]

theorem release_found (found : s.stack.find? name = some (key, parent)) :
    s.control (.release name) = .ok (resume s.committed s.stack.pending parent) := by
  simp [State.control, found]

/-- Releasing the transaction savepoint has the same plan as COMMIT. -/
theorem release_outer (found : s.stack.find? name = some (key, .idle)) :
    s.control (.release name) = s.control (.transaction .commit) := by
  have active : s.active := by cases h : s.stack <;> simp_all [Stack.find?, State.active]
  simp [State.control, found, active]

/-- Returning to an active parent cannot commit. -/
theorem resume_active (db : σ) (p : Option σ) (parent : Stack σ) (h : parent ≠ .idle) :
    ∃ next, resume db p parent = .local next ∧ next.committed = db ∧
      next.stack.pending = p ∧ next.active := by
  cases parent <;> simp_all [resume, Stack.pending, State.active]

theorem rollback_active (active : s.active) :
    s.control (.transaction .rollback) = .ok (.local ⟨s.committed, .idle⟩) := by
  simp [State.control, active]

/-- A failed statement produces neither an update nor a persistence request
regardless of transaction depth. -/
theorem statement_error {run : σ → Except ε (σ × α)} {e : ε}
    (failed : run s.visible = .error e) :
    s.statement run = .error e := by
  simp [State.statement, failed]

/-- A successful statement keeps its result and makes the edited snapshot
visible. The presence of a transaction does not change. -/
theorem statement_ok {run : σ → Except ε (σ × α)} {db : σ} {value : α}
    (edited : run s.visible = .ok (db, value)) :
    ∃ p, s.statement run = .ok (p, value) ∧ p.inMemory.visible = db ∧
      p.inMemory.active = s.active := by
  refine ⟨resume s.committed (some db) s.stack, by simp [State.statement, edited], ?_⟩
  cases h : s.stack <;> simp [h, resume, Plan.inMemory, State.visible, Stack.pending, State.active]

theorem publish_local {m : Type → Type} [Monad m] (persist : σ → m (Except ε Unit))
    (next : State σ) :
    (Plan.local next).publish persist = pure (.ok next) := rfl

theorem publish_inMemory {m : Type → Type} [Monad m] [LawfulMonad m] (p : Plan σ) :
    p.publish (fun _ => pure (.ok ()) : σ → m (Except ε Unit)) =
      pure (.ok p.inMemory) := by
  cases p <;> simp [Plan.publish, Plan.inMemory]

/-- A failed acknowledgement cannot yield a new session. -/
theorem publish_error {m : Type → Type} [Monad m] [LawfulMonad m]
    {db : σ} {persist : σ → m (Except ε Unit)} {e : ε}
    (failed : persist db = pure (.error e)) :
    (Plan.persist db).publish persist = pure (.error e) := by
  simp [Plan.publish, failed]

end Silmaril.Machine.SQLite.Session.Savepoint
