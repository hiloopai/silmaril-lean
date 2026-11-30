module

public import Silmaril.Servers.Redis.Trace.Defs
import Silmaril.Proofs.Servers.Redis.Trace

public section

namespace Silmaril.Servers.Redis.Trace

/-- An accepted program-order trace uses every completed call once, in client order. -/
theorem scSchedule_sound {Req : Type} {history order : History Req} {choices : List Nat}
    (accepted : scSchedule? history choices = some order) :
    SCOrder history order ∧ choices.length = history.length :=
  Proofs.Servers.Redis.Trace.scSchedule_sound accepted

/-- Every program-order permutation has a trace of remaining-list indices. -/
theorem scSchedule_complete {Req : Type} {history order : History Req}
    (ordered : SCOrder history order) :
    ∃ choices, scSchedule? history choices = some order :=
  Proofs.Servers.Redis.Trace.scSchedule_complete ordered

/-- Every accepted trace yields a concurrent observation of the core, including the
occurrence-indexed replies and the entire ending store. -/
theorem run_sound {store : Store} {history : History} {choices : List Nat} {outcome : Observation}
    (accepted : run store history choices = some outcome) :
    concurrent store history outcome :=
  (Proofs.Servers.Redis.Trace.run_sound accepted).1

/-- An accepted trace supplies exactly one choice per history entry. -/
theorem run_choice_count {store : Store} {history : History} {choices : List Nat}
    {outcome : Observation} (accepted : run store history choices = some outcome) :
    choices.length = history.length :=
  (Proofs.Servers.Redis.Trace.run_sound accepted).2

/-- Each concurrent observation of the core can be replayed by choosing the current
index of each successive occurrence in its linearization witness. -/
theorem run_complete {store : Store} {history : History} {outcome : Observation}
    (observed : concurrent store history outcome) :
    ∃ choices, run store history choices = some outcome :=
  Proofs.Servers.Redis.Trace.run_complete observed

end Silmaril.Servers.Redis.Trace
