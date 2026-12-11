module

public import Silmaril.Machine.SQLite.Session.Operation.Defs
public import Silmaril.Semantics.SQLite.Relational.Executor.Thms

@[expose] public section

namespace Silmaril.Machine.SQLite.Session.Operation

namespace DatabaseOps

universe u v w x y

variable {D : Type u} {Op : Type v} {Reply : Type w} {Err : Type x}

/-- Prepending a completed operation commutes with successful continuation. -/
theorem BatchOutcome.prepend_andThen (completed : Reply × D)
    (out : BatchOutcome D Reply Err) (next : D → BatchOutcome D Reply Err) :
    (out.prepend completed).andThen next = (out.andThen next).prepend completed := by
  obtain ⟨result, final⟩ := out
  obtain ⟨done, failure⟩ := result
  cases failure <;> rfl

/-- A head operation error stops the batch immediately and returns that
operation's poststate as the batch poststate. -/
theorem runBatch_cons_error [DatabaseOps D Op Reply Err] {db after : D} {op : Op}
    {rest : List Op} {error : Err}
    (h : DatabaseOps.run (D := D) (Op := Op) (Reply := Reply) (Err := Err) db op =
      (.error error, after)) :
    runBatch (D := D) (Op := Op) (Reply := Reply) (Err := Err) db (op :: rest) =
      (⟨[], some error⟩, after) := by
  simp [runBatch, h]

/-- A successful head operation records its immediate poststate and continues
from that poststate. -/
theorem runBatch_cons_ok [DatabaseOps D Op Reply Err] {db after : D} {op : Op}
    {rest : List Op} {reply : Reply}
    (h : DatabaseOps.run (D := D) (Op := Op) (Reply := Reply) (Err := Err) db op =
      (.ok reply, after)) :
    runBatch (D := D) (Op := Op) (Reply := Reply) (Err := Err) db (op :: rest) =
      (runBatch (D := D) (Op := Op) (Reply := Reply) (Err := Err) after rest).prepend
        (reply, after) := by
  simp [runBatch, h]

/-- Batch execution composes at list append boundaries using the first batch's
actual poststate. -/
theorem runBatch_append [DatabaseOps D Op Reply Err] (db : D) (first second : List Op) :
    runBatch (D := D) (Op := Op) (Reply := Reply) (Err := Err) db (first ++ second) =
      (runBatch (D := D) (Op := Op) (Reply := Reply) (Err := Err) db first).andThen
        (fun after => runBatch (D := D) (Op := Op) (Reply := Reply) (Err := Err) after second) := by
  induction first generalizing db with
  | nil => rfl
  | cons op rest ih =>
    cases h : DatabaseOps.run (D := D) (Op := Op) (Reply := Reply) (Err := Err) db op with
    | mk result after =>
      cases result with
      | error error => simp [runBatch, h, BatchOutcome.andThen]
      | ok reply =>
        simp [runBatch, h, ih, BatchOutcome.prepend_andThen]

variable {Obs : Type y} {observe : D → Obs}

/-- If each operation preserves an abstract observation, then the left-to-right
batch evaluator preserves it as well. No other laws are used. -/
theorem runBatch_preserves [DatabaseOps D Op Reply Err]
    [LawfulPreserves (D := D) (Op := Op) (Reply := Reply) (Err := Err) observe]
    (db : D) (ops : List Op) :
    observe (runBatch (D := D) (Op := Op) (Reply := Reply) (Err := Err) db ops).2 = observe db := by
  induction ops generalizing db with
  | nil => rfl
  | cons op rest ih =>
    unfold runBatch
    cases h : DatabaseOps.run (D := D) (Op := Op) (Reply := Reply) (Err := Err) db op with
    | mk result after =>
      have hop : observe after = observe db := by
        simpa [h] using
          (LawfulPreserves.run_preserves (D := D) (Op := Op) (Reply := Reply) (Err := Err)
            (observe := observe) db op)
      cases result with
      | error error => exact hop
      | ok reply =>
        exact Eq.trans (ih after) hop

/-- Shell admission failures leave the database unchanged before any database
operation is run. -/
theorem ShellAdapter.runFrame_admissionError {Sql Cmd : Type} [DatabaseOps D Op Reply Err]
    (adapter : ShellAdapter Sql Cmd Op Reply Err) {db : D}
    {frame : Silmaril.Machine.SQLite.Spec.Shell.Frame Sql Cmd}
    {diagnostic : Silmaril.Machine.SQLite.Spec.Shell.Diagnostic}
    (h : adapter.admit frame = .error diagnostic) :
    adapter.runFrame (D := D) (Op := Op) (Reply := Reply) (Err := Err) db frame =
      (.error diagnostic, db) := by
  simp [ShellAdapter.runFrame, h]

namespace LogicalStore

open Silmaril.Machine.SQLite.VirtualMachine.Writable (Row Store)

/-- The landed in-memory logical-store read adapter is read-only with respect
to the logical store poststate. -/
theorem read_poststate (store : Store) (request : LogicalStore.Read) :
    (DatabaseOps.run
      (D := Store)
      (Op := LogicalStore.Read)
      (Reply := Option Row)
      (Err := Empty) store request).2 = store := by
  obtain ⟨table, key⟩ := request
  simp [DatabaseOps.run]

instance : LawfulPreserves
    (D := Store)
    (Op := LogicalStore.Read)
    (Reply := Option Row)
    (Err := Empty)
    (fun store : Store => store) where
  run_preserves := read_poststate

/-- Generic batch preservation specialized to the landed in-memory logical-store
read adapter. -/
theorem runBatch_poststate (store : Store) (reads : List LogicalStore.Read) :
    (runBatch
      (D := Store)
      (Op := LogicalStore.Read)
      (Reply := Option Row)
      (Err := Empty) store reads).2 = store :=
  runBatch_preserves
    (D := Store)
    (Op := LogicalStore.Read)
    (Reply := Option Row)
    (Err := Empty)
    (observe := fun store : Store => store) store reads

end LogicalStore

namespace CatalogSnapshot

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.CatalogExecutor

/-- The catalog-snapshot point-read instance preserves the logical catalog and
read-only session observations. Backing/cache/exchanges remain representation
fields and are not constrained by this law. -/
instance {Expr : Type} {sem : TableSemantics SqlValue Affinity Expr} :
    LawfulPreserves
      (D := Connection (profile sem))
      (Op := Invocation Names)
      (Reply := SelectResult SqlValue)
      (Err := StatementError ResolveError Empty)
      catalogSessionView where
  run_preserves db call := by
    apply Prod.ext
    · exact (Executor.execute_connection (executor sem) db call).1
    · exact (Executor.execute_connection (executor sem) db call).2

/-- The checked catalog-snapshot boundary also preserves the logical catalog and
read-only session observations, including unsupported-profile replies. -/
instance {Expr : Type} {sem : TableSemantics SqlValue Affinity Expr} :
    LawfulPreserves
      (D := Connection (profile sem))
      (Op := CheckedRequest Names)
      (Reply := CheckedReply (profile sem))
      (Err := Empty)
      catalogSessionView where
  run_preserves db request := by
    cases request with
    | unsupported feature => rfl
    | invoke call =>
      apply Prod.ext
      · exact (Executor.execute_connection (executor sem) db call).1
      · exact (Executor.execute_connection (executor sem) db call).2

/-- Consequently, any batch of admitted catalog-snapshot point reads preserves
the logical catalog and read-only session observations. -/
theorem runBatch_catalogSession
    {Expr : Type} {sem : TableSemantics SqlValue Affinity Expr}
    (db : Connection (profile sem)) (calls : List (Invocation Names)) :
    catalogSessionView ((runBatch
      (D := Connection (profile sem))
      (Op := Invocation Names)
      (Reply := SelectResult SqlValue)
      (Err := StatementError ResolveError Empty) db calls).2) = catalogSessionView db :=
  runBatch_preserves
    (D := Connection (profile sem))
    (Op := Invocation Names)
    (Reply := SelectResult SqlValue)
    (Err := StatementError ResolveError Empty)
    (observe := catalogSessionView) db calls

end CatalogSnapshot

end DatabaseOps

end Silmaril.Machine.SQLite.Session.Operation
