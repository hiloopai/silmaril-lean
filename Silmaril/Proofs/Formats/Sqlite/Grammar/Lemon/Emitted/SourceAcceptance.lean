module
public import Silmaril.Formats.Lemon.Semantics.Execution.SourceLoop.Acceptance.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Emitted.Thms

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Emitted

open Silmaril.Formats.Lemon.Runtime (Machine)
open Silmaril.Formats.Lemon.Semantics (QueryBridge keyInput)
open Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted (Profile)

/-- The source projection orders the fallback entries for the packed
certificate. Its decoded controls still supply the local facts used by the
policy of the snapshot in its original order. -/
public theorem source_query_bridge (profile : Profile) :
    QueryBridge (profile.normalized.pushTable profile.grammar).queries
      (profile.normalized.tables.forPush profile.grammar).queries profile.replayPolicy := by
  have replay := profile.machine_eq (id : Unit → Unit)
  rw [profile.pushTable_eq] at replay
  have machineEq :
      (profile.normalized.pushTable profile.grammar).machine (id : Unit → Unit) =
        (profile.normalized.tables.forPush profile.grammar).machine (id : Unit → Unit) :=
    Option.some.inj replay
  exact {
    decide control look := congrArg (fun machine => machine.decide control (keyInput look)) machineEq
    production _ _ _ := rfl
    shiftValid _ _ target _ valid :=
      (congrArg (fun machine => machine.validTarget target) machineEq).trans valid
    goto base id _ target _ _ hit :=
      ⟨(congrArg (fun machine => machine.goto id base) machineEq).trans hit.1,
       (congrArg (fun machine => machine.validTarget target) machineEq).trans hit.2⟩
  }

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Emitted
