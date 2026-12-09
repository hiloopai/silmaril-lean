module

public import Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Language.Defs

/-! # Savepoints for a single SQLite session

The snapshot parameter covers the whole rollbackable database, including
schema. Run one statement at a time on immutable values. Connection-local
observations such as the last inserted rowid belong outside the snapshot.

Name lookup and scope follow SQLite 3.54.1 `OP_Savepoint` and
<https://sqlite.org/lang_savepoint.html>. Names arrive dequoted and NUL-free.
BEGIN modes have the same logical effect here. There is no lock or pager model.
-/
@[expose] public section

namespace Silmaril.Machine.SQLite.Session.Savepoint

open Silmaril.Formats.Sqlite.Sql.Transactions.Lemon (TransactionStatement)

variable {σ α ε : Type}

/-- A named frame freezes its parent. Each active frame holds the latest
write in scope, including inherited writes. `none` denotes the committed
snapshot, so unwinding to a clean checkpoint also clears the need to persist. -/
inductive Stack (σ : Type) where
  | idle
  | begun (pending : Option σ)
  | named (name : String) (pending : Option σ) (parent : Stack σ)

def Stack.pending : Stack σ → Option σ
  | .idle => none
  | .begun p | .named _ p _ => p

def Stack.push (stack : Stack σ) (name : String) : Stack σ :=
  .named name stack.pending stack

/-- The most recent matching name in its original spelling and the stack
at the time it was opened. Lean's `String.toLower` folds only ASCII. -/
def Stack.find? (name : String) : Stack σ → Option (String × Stack σ)
  | .idle | .begun _ => none
  | .named key _ parent =>
    if name.toLower == key.toLower then some (key, parent) else parent.find? name

structure State (σ : Type) where
  committed : σ
  stack : Stack σ := .idle

def State.active (s : State σ) : Bool :=
  match s.stack with
  | .idle => false
  | _ => true

def State.visible (s : State σ) : σ :=
  s.stack.pending.getD s.committed

/-- Only a successful write crossing the outer boundary requires persistence. -/
inductive Plan (σ : Type) where
  | local (next : State σ)
  | persist (candidate : σ)

/-- Transfer pending writes to the surviving scope, or finish the transaction. -/
def resume (committed : σ) (pending : Option σ) : Stack σ → Plan σ
  | .idle =>
    match pending with
    | none => .local ⟨committed, .idle⟩
    | some db => .persist db
  | .begun _ => .local ⟨committed, .begun pending⟩
  | .named name _ parent => .local ⟨committed, .named name pending parent⟩

inductive Control where
  | transaction (stmt : TransactionStatement)
  | savepoint (name : String)
  | rollbackTo (name : String)
  | release (name : String)

/-- An error supplies no replacement state. RELEASE merges all writes
through the target. ROLLBACK TO reopens the target on its frozen parent. -/
def State.control (s : State σ) : Control → Except String (Plan σ)
  | .transaction (.begin _) =>
    if s.active then .error "cannot start a transaction within a transaction"
    else .ok (.local ⟨s.committed, .begun none⟩)
  | .transaction .commit =>
    if s.active then .ok (resume s.committed s.stack.pending .idle)
    else .error "cannot commit - no transaction is active"
  | .transaction .rollback =>
    if s.active then .ok (.local ⟨s.committed, .idle⟩)
    else .error "cannot rollback - no transaction is active"
  | .savepoint name => .ok (.local ⟨s.committed, s.stack.push name⟩)
  | .rollbackTo name =>
    match s.stack.find? name with
    | none => .error ("no such savepoint: " ++ name)
    | some (key, parent) => .ok (.local ⟨s.committed, parent.push key⟩)
  | .release name =>
    match s.stack.find? name with
    | none => .error ("no such savepoint: " ++ name)
    | some (_, parent) => .ok (resume s.committed s.stack.pending parent)

/-- Stage one whole mutating statement with SQLite's default ABORT semantics.
An error discards even a successful prefix of a multi-row edit. Reads use
`visible` directly. Other conflict actions need their own outcome handling. -/
def State.statement (s : State σ) (run : σ → Except ε (σ × α)) :
    Except ε (Plan σ × α) :=
  match run s.visible with
  | .error e => .error e
  | .ok (db, result) => .ok (resume s.committed (some db) s.stack, result)

/-- Accept a plan for an in-memory connection. -/
def Plan.inMemory : Plan σ → State σ
  | .local next => next
  | .persist db => ⟨db, .idle⟩

/-- A file-backed caller installs the returned state and emits success only
on `.ok`. On error keep the input session, including all its savepoints.
The callback owns file atomicity and must report persistence errors. -/
def Plan.publish {m : Type → Type} [Monad m] (plan : Plan σ)
    (persist : σ → m (Except ε Unit)) : m (Except ε (State σ)) :=
  match plan with
  | .local next => pure (.ok next)
  | .persist db => do
    match ← persist db with
    | .ok () => pure (.ok ⟨db, .idle⟩)
    | .error e => pure (.error e)

end Silmaril.Machine.SQLite.Session.Savepoint
