module

public import Silmaril.Formats.Sqlite.Defs
public import Silmaril.Formats.Sqlite.Sql.Transactions.Lemon.Language.Defs
public import Mathlib.Data.Set.Operations

/-! # Typed SQLite shell observations

This module is a shell-session vocabulary only. It records typed input frames,
typed replies and explicit byte output from a shell process. It does not assume a
parser, interpreter, renderer, CLI adapter, VFS, host filesystem or publication
backend.

`Trace` is a finite list of shell observations, ordered oldest first. Finite
trace sets can express prefix safety directly. Progress/liveness is represented
only as an explicit extension property under a caller-supplied completion or
fairness assumption; membership in a finite list language alone does not promise
that more observations will arrive. -/

@[expose] public section
namespace Silmaril.Machine.SQLite.Spec.Shell

open Silmaril.Formats (Bytes)
open Silmaril.Formats.Sqlite (Value)
open Silmaril.Formats.Sqlite.Sql.Transactions.Lemon (TransactionStatement)

/-- Driver request identifiers correlate dispatched frames, semantic replies
and any ordered rendering explicitly attributed to the frame. -/
abbrev RequestId := Nat

/-- Use `Empty` to exclude shell commands. An unparsed frame retains its source. -/
inductive Action (Sql : Type) (Cmd : Type := Empty) where
  | sql (stmt : Sql)
  | transaction (stmt : TransactionStatement)
  | savepoint (name : String)
  | rollbackTo (name : String)
  | release (name : String)
  | command (cmd : Cmd)
  | unparsed
  deriving DecidableEq

/-- One shell input frame: the original source and its typed classification. -/
structure Frame (Sql : Type) (Cmd : Type := Empty) where
  source : String
  action : Action Sql Cmd
  deriving DecidableEq

variable {Sql Cmd : Type}

/-- Apply to a whole dispatched frame. The parse error belongs in the reply. -/
def Frame.ofParse {ε : Type} (source : String) (parsed : Except ε (Action Sql Cmd)) :
    Frame Sql Cmd :=
  ⟨source, parsed.toOption.getD .unparsed⟩

/-- Ordered result labels. Duplicates are meaningful and allowed. -/
abbrev ColumnLabels := List String

/-- One SQLite result row. Values are SQLite's five storage classes. -/
abbrev Row := List Value

/-- Typed shell results. Ordered column labels are present even when there are no rows. -/
inductive Result where
  | rows (columns : ColumnLabels) (rows : List Row)
  | schema
  | changed (count : Nat)
  | control
  | command
  deriving DecidableEq

/-- The boundary reporting an error. No SQLite extended result code is inferred. -/
inductive Origin where
  | input | admission | parse | execution | publication | output | session
  deriving DecidableEq

structure Diagnostic where
  origin : Origin
  message : String
  deriving DecidableEq

abbrev Reply := Except Diagnostic Result

inductive Stream where
  | stdout | stderr
  deriving DecidableEq

/-- Semantic shell events and actual process output share one order. A skipped
frame needs no dispatch. `eof` records exhaustion of the logical input;
`stop` records an early driver stop before logical EOF. -/
inductive Observation (Sql : Type) (Cmd : Type := Empty) where
  | request (id : RequestId) (frame : Frame Sql Cmd)
  | reply (id : RequestId) (outcome : Reply)
  | diagnostic (error : Diagnostic)
  | render (id : Option RequestId) (stream : Stream) (bytes : Bytes)
  | stop
  | eof
  | exit (code : UInt32)

/-- The process-output view contains only explicit render/exit observations. -/
inductive ProcessEvent where
  | chunk (stream : Stream) (bytes : Bytes)
  | exit (code : UInt32)
  deriving DecidableEq

/-- Project the process-output part of a shell observation, if one was observed. -/
def Observation.process? : Observation Sql Cmd → Option ProcessEvent
  | .render _ stream bytes => some (.chunk stream bytes)
  | .exit code => some (.exit code)
  | _ => none

/-- Shell-only traces are first-class finite lists of shell observations. -/
abbrev Trace (Sql : Type) (Cmd : Type := Empty) := List (Observation Sql Cmd)

/-- A set of finite shell traces. No closure property is built in. -/
abbrev TraceSet (Sql : Type) (Cmd : Type := Empty) := Set (Trace Sql Cmd)

/-- An adapter maps its private events to `none`. Surviving shell observations keep their order. -/
def project {E : Type} (view : E → Option (Observation Sql Cmd)) (log : List E) :
    Trace Sql Cmd :=
  log.filterMap view

/-- Project only explicit process-output observations. Shell legality alone adds no output. -/
def Trace.process (tr : Trace Sql Cmd) : List ProcessEvent :=
  tr.filterMap Observation.process?

/-- Possibility semantics. Several concrete logs may have the same observations. -/
def projectSet {E : Type} (view : E → Option (Observation Sql Cmd)) (logs : Set (List E)) :
    TraceSet Sql Cmd :=
  project view '' logs

namespace TraceSet

/-- Finite-prefix safety: every finite prefix of an allowed trace is allowed. -/
def PrefixClosed (L : TraceSet Sql Cmd) : Prop :=
  ∀ ⦃t u : Trace Sql Cmd⦄, t ++ u ∈ L → t ∈ L

/-- Alias emphasizing that this is finite-prefix safety, not an infinite-trace theorem. -/
abbrev FinitePrefixSafety (L : TraceSet Sql Cmd) : Prop := PrefixClosed L

/-- A progress target from `t`: some finite extension remains in the language and is done. -/
def ExtendsTo (L : TraceSet Sql Cmd) (done : Trace Sql Cmd → Prop) (t : Trace Sql Cmd) : Prop :=
  ∃ u : Trace Sql Cmd, t ++ u ∈ L ∧ done (t ++ u)

/-- Progress/liveness as an explicit finite-extension obligation. -/
def Progress (L : TraceSet Sql Cmd) (enabled done : Trace Sql Cmd → Prop) : Prop :=
  ∀ ⦃t : Trace Sql Cmd⦄, t ∈ L → enabled t → ExtendsTo L done t

/-- Progress available only under an explicit completion/fairness assumption. -/
def ProgressUnder (fair : Prop) (L : TraceSet Sql Cmd)
    (enabled done : Trace Sql Cmd → Prop) : Prop :=
  fair → Progress L enabled done

end TraceSet

end Silmaril.Machine.SQLite.Spec.Shell
