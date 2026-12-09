module

public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models.Anchored.Defs

@[expose] public section

/-! # Scoped immutability and external writers for the store model

A `Scope N` is a predicate on (VFS name, path) pairs; `Scope.global`, `Scope.vfs n`
and `Scope.path n p` are the three standard granularities. Two notions are kept
apart:

* **No external writers** constrains only the *ambient* relation: no gap transition
  changes a file in scope (`NoExternalWriters`). `Quiet S env` is the restriction of
  `env` to such transitions. The logged operations may still change files in scope.
* **Immutability** (`Immutable`) is effectwise and constrains *every* visited
  state, after model steps and inside gaps alike: the in-scope part of the store
  stays equal to its value at the start (`Frozen` of `Store.restrict S`).
* **No write attempts** (`NoWriteAttempts`) is a property of the log only: no
  `write` event targets the scope. A failed write, a write of identical bytes and a
  write that is later undone are attempts that the effectwise notion permits or
  rejects differently; see `Checks`.

None of these is read off a log by itself. A log constrains which runs are
possible; whether the ambient relation contained writers is an assumption on `env`
(`Replay.Thms`: `run_mono` and `replay_le_run`, so allowing more ambient writers
never rejects a log that was accepted without them). -/

namespace Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models

open Silmaril.Machine.SqliteVfs (Bytes)

variable {N : Type}

/-- A set of (VFS name, path) pairs. -/
abbrev Scope (N : Type) := N → String → Prop

namespace Scope

/-- Every file of every VFS. -/
def global : Scope N := fun _ _ => True

/-- Every path of one VFS. -/
def vfs (n : N) : Scope N := fun n' _ => n' = n

/-- One path of one VFS. -/
def path (n : N) (p : String) : Scope N := fun n' p' => n' = n ∧ p' = p

end Scope

/-- The part of a store inside a scope. -/
def Store.restrict (S : Scope N) (s : Store N) : {q : N × String // S q.1 q.2} → Option Bytes :=
  fun q => s q.1.1 q.1.2

/-- Two stores agree on every file in scope (presence and contents). -/
def Store.AgreeOn (S : Scope N) (s s' : Store N) : Prop :=
  ∀ n p, S n p → s n p = s' n p

/-- The operation is a write attempt on a file in scope, whatever its outcome. -/
def WritesTo (S : Scope N) : Op N → Prop
  | .write n p _ _ => S n p
  | _ => False

/-- The log contains no write attempt on the scope. -/
def NoWriteAttempts (S : Scope N) (tr : Trace N) : Prop :=
  ∀ e ∈ tr, ¬ WritesTo S e.op

/-- No ambient transition changes a file in scope. -/
def NoExternalWriters (S : Scope N) (env : Store N → Store N → Prop) : Prop :=
  ∀ a b, env a b → Store.AgreeOn S a b

/-- The ambient transitions that leave the scope unchanged. -/
def Quiet (S : Scope N) (env : Store N → Store N → Prop) : Store N → Store N → Prop :=
  fun a b => env a b ∧ Store.AgreeOn S a b

/-- Effectwise immutability of a run: some interleaving explains the log while every
visited store agrees with the start store on the scope. -/
def Immutable (S : Scope N) (env : Store N → Store N → Prop) (step : Step (Store N) N)
    (s : Store N) (tr : Trace N) (t : Store N) : Prop :=
  Frozen (Store.restrict S) env step s tr t

end Silmaril.Machine.SQLite.Spec.Vfs.Trace.Models
