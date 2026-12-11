module

/-! Ordering for one rollback-journal rebuild in DELETE mode.
The backend owns the files and holds exclusion through the terminal result.
This module has no file operations and does not validate a candidate. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum.Rollback

inductive Op where
  | lock | checkSource | create | writeBody | syncBody | syncCreate
  | activate | syncActive | closeJournal
  | writeDb | truncateDb | syncDb | unlink | syncDelete
  deriving DecidableEq, Repr

/-- An error may arrive after an effect. Never delete undo on a failed
write or assume an unlink reporting an error left the journal intact. -/
inductive Failure where
  | refused | untouched | inspectJournal | recover | uncertain
  deriving DecidableEq, Repr

def Op.failure : Op → Failure
  | .lock | .checkSource => .refused
  | .create | .writeBody | .syncBody | .syncCreate => .untouched
  | .activate => .inspectJournal
  | .syncActive | .closeJournal | .writeDb | .truncateDb | .syncDb => .recover
  | .unlink | .syncDelete => .uncertain

def stage : List Op :=
  [.lock, .checkSource, .create, .writeBody, .syncBody, .syncCreate]

def arm : List Op := [.activate, .syncActive, .closeJournal]

def replace : List Op := [.writeDb, .truncateDb, .syncDb]

def commit : List Op := [.unlink, .syncDelete]

def schedule : List Op := stage ++ arm ++ replace ++ commit

/-- True acknowledges a complete operation. A short write is a failure.
A failed call ends the sequence even if some bytes already changed. -/
def execute {m : Type → Type} [Monad m] (perform : Op → m Bool) : List Op → m (Except Op Unit)
  | [] => pure (.ok ())
  | op :: rest => do
      if ← perform op then execute perform rest else pure (.error op)

/-- Only success of the entire schedule acknowledges commit. Candidates,
preimages and matching undo bytes are external to this controller. -/
def run {m : Type → Type} [Monad m] (perform : Op → m Bool) : m (Except Op Unit) :=
  execute perform schedule

end Silmaril.Formats.Sqlite.Vacuum.Rollback
