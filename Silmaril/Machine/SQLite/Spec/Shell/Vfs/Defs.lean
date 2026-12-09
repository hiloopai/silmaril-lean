module

public import Silmaril.Machine.SQLite.Spec.Shell.Defs
public import Silmaril.Machine.SQLite.Spec.Vfs.Trace.Defs

/-! # Combined shell/VFS traces

This layer keeps shell-session observations and VFS observations in one ordered
finite trace, then defines projections back to shell-only and VFS-only traces.
The combined trace is deliberately separate from `Spec.Shell`: a legal shell
trace alone does not imply any VFS effect, and a VFS trace alone does not imply
process output or a shell reply. -/

@[expose] public section
namespace Silmaril.Machine.SQLite.Spec.Shell.Vfs

/-- One combined observation, keeping the original typed shell or VFS event. -/
inductive Event (N Sql : Type) (Cmd : Type := Empty) where
  | shell (obs : Silmaril.Machine.SQLite.Spec.Shell.Observation Sql Cmd)
  | vfs (event : Silmaril.Machine.SQLite.Spec.Vfs.Event N)

/-- Combined finite traces, ordered oldest first. -/
abbrev Trace (N Sql : Type) (Cmd : Type := Empty) := List (Event N Sql Cmd)

/-- Combined finite trace languages. -/
abbrev TraceSet (N Sql : Type) (Cmd : Type := Empty) := Set (Trace N Sql Cmd)

namespace Event

variable {N Sql Cmd : Type}

/-- Shell projection of one combined event. -/
def shell? : Event N Sql Cmd → Option (Silmaril.Machine.SQLite.Spec.Shell.Observation Sql Cmd)
  | .shell obs => some obs
  | .vfs _ => none

/-- VFS projection of one combined event. -/
def vfs? : Event N Sql Cmd → Option (Silmaril.Machine.SQLite.Spec.Vfs.Event N)
  | .shell _ => none
  | .vfs event => some event

end Event

variable {N Sql Cmd : Type}

/-- Ordered shell projection of a combined trace. -/
def Trace.shell (tr : Trace N Sql Cmd) : Silmaril.Machine.SQLite.Spec.Shell.Trace Sql Cmd :=
  tr.filterMap Event.shell?

/-- Ordered VFS projection of a combined trace. -/
def Trace.vfs (tr : Trace N Sql Cmd) : Silmaril.Machine.SQLite.Spec.Vfs.Trace N :=
  tr.filterMap Event.vfs?

/-- Inject a shell-only trace into the combined language. -/
def Trace.ofShell (tr : Silmaril.Machine.SQLite.Spec.Shell.Trace Sql Cmd) : Trace N Sql Cmd :=
  tr.map Event.shell

/-- Inject a VFS-only trace into the combined language. -/
def Trace.ofVfs (tr : Silmaril.Machine.SQLite.Spec.Vfs.Trace N) : Trace N Sql Cmd :=
  tr.map Event.vfs

namespace TraceSet

/-- Project a combined language to its shell observations. -/
def shell (L : TraceSet N Sql Cmd) : Silmaril.Machine.SQLite.Spec.Shell.TraceSet Sql Cmd :=
  Trace.shell '' L

/-- Project a combined language to its VFS observations. -/
def vfs (L : TraceSet N Sql Cmd) : Silmaril.Machine.SQLite.Spec.Vfs.TraceSet N :=
  Trace.vfs '' L

end TraceSet

end Silmaril.Machine.SQLite.Spec.Shell.Vfs
