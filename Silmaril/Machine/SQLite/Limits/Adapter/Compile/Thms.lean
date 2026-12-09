module

public import Silmaril.Machine.SQLite.Limits.Adapter.Compile.Defs
import Silmaril.Proofs.Machine.SQLite.Limits.Adapter.Compile.Script

/-!
# Properties of the Writable.Compile limit adapter
-/

@[expose] public section

namespace Silmaril.SQLite.Limits.Adapter.Compile

open Silmaril.Machine.SQLite.VirtualMachine.Writable.Compile (Stmt)

/-- If every statement in a script is within a profile, the merged
    script metrics are within the same profile. -/
theorem scriptWithinLimits_of_all {stmts : List Stmt} {p : LimitProfile}
    (hall : ∀ (s : Stmt), s ∈ stmts → WithinLimits (measureStmt s) p) :
    WithinLimits (measureScript stmts) p :=
  Proofs.scriptWithinLimits_of_all hall

end Silmaril.SQLite.Limits.Adapter.Compile
