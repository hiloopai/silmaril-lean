module

public import Silmaril.Machine.SQLite.Spec.Shell.Defs
public import Silmaril.Machine.SQLite.VirtualMachine.Writable.Defs
public import Silmaril.Semantics.SQLite.Relational.Executor.Catalog.Defs
public import Silmaril.Semantics.Relational.Query.Defs

/-!
# D-parameterized SQLite shell/database operations

This module introduces a narrow executable boundary for database operations that
can be driven from typed shell frames. It deliberately does not parse SQL, choose
a storage representation, require IO, or attach laws to runtime operations.

The executable API is `DatabaseOps`: given an abstract database state `D` and an
operation `Op`, it returns either an ordinary operation error or a reply, paired
with the poststate. Laws about observations are separate `Prop` classes over a
fixed instance.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.Session.Operation

open Silmaril.Relational (StatefulQueryRel)
open Silmaril.SQLite.Relational

universe u v w x y z

/-- Executable stateful database operations. The state `D` is abstract: an
implementation can use an in-memory snapshot, a cache handle, a VFS-backed
handle, or another representation. Operation failure is an ordinary result and
still carries the operation poststate. -/
class DatabaseOps (D : Type u) (Op : Type v) (Reply : Type w) (Err : Type x) where
  run : D → Op → Except Err Reply × D

namespace DatabaseOps

variable {D : Type u} {Op : Type v} {Reply : Type w} {Err : Type x}

/-- The graph of an executable database operation, reusing the existing
stateful query relation shape. -/
def denote [DatabaseOps D Op Reply Err] : StatefulQueryRel D Op (Except Err Reply) :=
  fun db op result after => DatabaseOps.run db op = (result, after)

/-- Successful replies and their immediate poststates, plus the first operation
error if one occurs. The final state is kept outside the result so callers can
observe a failing operation's poststate. -/
structure BatchResult (D : Type u) (Reply : Type w) (Err : Type x) where
  completed : List (Reply × D)
  failure : Option Err

abbrev BatchOutcome (D : Type u) (Reply : Type w) (Err : Type x) :=
  BatchResult D Reply Err × D

namespace BatchOutcome

/-- Prepend one completed operation, preserving call order when used by
`runBatch`. -/
def prepend (completed : Reply × D) (outcome : BatchOutcome D Reply Err) :
    BatchOutcome D Reply Err :=
  (⟨completed :: outcome.1.completed, outcome.1.failure⟩, outcome.2)

/-- Continue with the second batch only when the first one has no operation
error, using the first batch's actual poststate. -/
def andThen (first : BatchOutcome D Reply Err) (next : D → BatchOutcome D Reply Err) :
    BatchOutcome D Reply Err :=
  match first.1.failure with
  | some _ => first
  | none =>
    let rest := next first.2
    (⟨first.1.completed ++ rest.1.completed, rest.1.failure⟩, rest.2)

end BatchOutcome

/-- Execute operations left-to-right and stop at the first operation error.
Successful replies record the poststate immediately after that operation; a
failure's poststate is the batch poststate. -/
def runBatch [DatabaseOps D Op Reply Err] (db : D) : List Op → BatchOutcome D Reply Err
  | [] => (⟨[], none⟩, db)
  | op :: rest =>
    match DatabaseOps.run db op with
    | (.error error, after) => (⟨[], some error⟩, after)
    | (.ok reply, after) => (runBatch after rest).prepend (reply, after)

/-- Shell-facing admission and rendering for one typed frame. This is not a
parser: callers supply already typed frames and keep their supported/rejected
policy in `admit`. -/
structure ShellAdapter (Sql Cmd : Type) (Op : Type v) (Reply : Type w) (Err : Type x) where
  admit : Silmaril.Machine.SQLite.Spec.Shell.Frame Sql Cmd →
    Except Silmaril.Machine.SQLite.Spec.Shell.Diagnostic Op
  reply : Reply → Silmaril.Machine.SQLite.Spec.Shell.Result
  fault : Err → Silmaril.Machine.SQLite.Spec.Shell.Diagnostic

namespace ShellAdapter

variable {Sql Cmd : Type}

/-- Execute one admitted shell frame. Admission errors leave the database
unchanged; operation errors keep the operation poststate. -/
def runFrame [DatabaseOps D Op Reply Err]
    (adapter : ShellAdapter Sql Cmd Op Reply Err) (db : D)
    (frame : Silmaril.Machine.SQLite.Spec.Shell.Frame Sql Cmd) :
    Except Silmaril.Machine.SQLite.Spec.Shell.Diagnostic
      Silmaril.Machine.SQLite.Spec.Shell.Result × D :=
  match adapter.admit frame with
  | .error diagnostic => (.error diagnostic, db)
  | .ok op =>
    match DatabaseOps.run db op with
    | (.error error, after) => (.error (adapter.fault error), after)
    | (.ok reply, after) => (.ok (adapter.reply reply), after)

end ShellAdapter

/-- A law class for abstract observations preserved by the executable
operation. It is separate from `DatabaseOps`, so runtime definitions do not
carry proofs and implementations do not expose their storage invariants. -/
class LawfulPreserves [DatabaseOps D Op Reply Err] {Obs : Type y} (observe : D → Obs) : Prop where
  run_preserves : ∀ (db : D) (op : Op),
    observe (DatabaseOps.run (D := D) (Op := Op) (Reply := Reply) (Err := Err) db op).2 =
      observe db

/-- Observation of the logical catalog and user-visible read-only session fields
from the D3 connection shape. -/
def catalogSessionView {p : Profile} (db : Connection p) : p.Catalog × Session :=
  (db.catalog, db.session)

namespace LogicalStore

open Silmaril.Machine.SQLite.VirtualMachine.Writable (TableId Row Store)

/-- A stable landed in-memory logical-store read operation, adapted to the
generic operation API. Missing tables and missing rows are exactly the existing
logical-store observation (`none`); this adapter adds no repaired row storage,
I/O, or D3 denotation. -/
structure Read where
  table : TableId
  key : Int

/-- Thin adapter for a landed `Store`/`Rows.lookup` read. The operation is
read-only and distinguishes neither a missing table nor a missing row beyond the
existing `none` observation. -/
instance : DatabaseOps Store Read (Option Row) Empty where
  run store request :=
    let reply := match store request.table with
      | none => none
      | some rows => rows.lookup request.key
    (.ok reply, store)

end LogicalStore

namespace CatalogSnapshot

open Silmaril.SQLite.Relational.CatalogExecutor

/-- The existing catalog-snapshot point-read executor as a `DatabaseOps` instance.
Statement errors remain ordinary operation errors; the backing/cache/exchange
representation stays abstract behind the existing D3 connection profile. -/
instance {Expr : Type} {sem : TableSemantics SqlValue Affinity Expr} :
    DatabaseOps (Connection (profile sem)) (Invocation Names) (SelectResult SqlValue)
      (StatementError ResolveError Empty) where
  run db call := (executor sem).execute db call

/-- The checked boundary treats profile rejections as ordinary checked replies,
matching the existing `CheckedRequest` API. -/
instance {Expr : Type} {sem : TableSemantics SqlValue Affinity Expr} :
    DatabaseOps (Connection (profile sem)) (CheckedRequest Names) (CheckedReply (profile sem)) Empty where
  run db request :=
    let out := (executor sem).check db request
    (.ok out.1, out.2)

end CatalogSnapshot

end DatabaseOps

end Silmaril.Machine.SQLite.Session.Operation
