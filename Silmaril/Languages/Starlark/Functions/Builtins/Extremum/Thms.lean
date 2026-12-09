module

public import Silmaril.Languages.Starlark.Functions.Builtins.Extremum.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Extremum

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (RuneCursor SequentialCursor finishState)

variable {kind : ExtremumKind} {calls : Lists.Value → State → Outcome Lists.Value → Prop}
  {key : Lists.Value → Meaning Lists.Value}

theorem scansExtremum_iff (agree : ∀ v s o, calls v s o ↔ key v s = o)
    (fuel : Nat) (cursor : SequentialCursor) (best : Option Candidate) (s : State) (out : Outcome Lists.Value) :
    (∃ visits, ScansExtremum kind calls fuel cursor best s visits out) ↔ scanExtremum kind key fuel cursor best s = out :=
  Proofs.Languages.Starlark.Functions.Builtins.scansExtremum_iff agree fuel cursor best s out

theorem extremizes_iff (agree : ∀ v s o, calls v s o ↔ key v s = o)
    (input : ExtremumInput) (s : State) (out : Outcome Lists.Value) :
    Extremizes kind calls input s out ↔ extremumAt kind key input s = out :=
  Proofs.Languages.Starlark.Functions.Builtins.extremizes_iff agree input s out

theorem extremizes_mono {runs : Lists.Value → State → Outcome Lists.Value → Prop}
    (lift : ∀ v s o, calls v s o → runs v s o) {input : ExtremumInput} {s : State} {out : Outcome Lists.Value}
    (ran : Extremizes kind calls input s out) : Extremizes kind runs input s out :=
  Proofs.Languages.Starlark.Functions.Builtins.extremizes_mono lift ran

theorem extremumCalls_iff (kind : ExtremumKind) (actual : Actual) (s : State) (out : Outcome Lists.Value) :
    ExtremumCalls kind actual s out ↔ extremumCall kind actual s = out :=
  Proofs.Languages.Starlark.Functions.Builtins.extremumCalls_iff kind actual s out

theorem extremum_iterators (kind : ExtremumKind) (key : Lists.Value → Meaning Lists.Value)
    (input : ExtremumInput) (s : State) : (finishState (extremumAt kind key input s)).iterators = s.iterators :=
  Proofs.Languages.Starlark.Functions.Builtins.extremum_iterators kind key input s

/-- The scan introduces no state change of its own, including on exhaustion,
comparison faults and cutoff. Its state is precisely that of the last key. -/
theorem scan_exit_state {fuel : Nat} {cursor : SequentialCursor} {best : Option Candidate} {s : State}
    {visits : List Lists.Value} {out : Outcome Lists.Value}
    (run : ScansExtremum kind calls fuel cursor best s visits out) :
    finishState out = s ∨ ∃ v before last, calls v before last ∧ finishState out = finishState last :=
  Proofs.Languages.Starlark.Functions.Builtins.scan_exit_state run

/-- The unkeyed scan neither allocates nor changes state, on any exit. -/
theorem identityExtremum_state (kind : ExtremumKind) (input : ExtremumInput) (s : State) :
    finishState (extremumAt kind pure input s) = s :=
  Proofs.Languages.Starlark.Functions.Builtins.identityExtremum_state kind input s

/-- Starting without an incumbent, success returns a reached yield. -/
theorem scan_reference {fuel : Nat} {cursor : SequentialCursor} {best : Option Candidate}
    {s final : State} {visits : List Lists.Value} {item : Lists.Value}
    (run : ScansExtremum kind calls fuel cursor best s visits (.ok item final)) :
    item ∈ visits ∨ ∃ chosen, best = some chosen ∧ item = chosen.1 :=
  Proofs.Languages.Starlark.Functions.Builtins.scan_reference run

/-- The operational trace visits a prefix and charges exactly one unit per
key call, including one that fails. `collect` is a specification only. -/
theorem scan_visits_prefix {fuel : Nat} {cursor : SequentialCursor} {best : Option Candidate}
    {s : State} {visits : List Lists.Value} {out : Outcome Lists.Value}
    (run : ScansExtremum kind calls fuel cursor best s visits out) :
    visits.length ≤ fuel ∧ ∃ tail, cursor.collect = visits ++ tail :=
  Proofs.Languages.Starlark.Functions.Builtins.scan_visits_prefix run

/-- An immutable view captures no heap guard, does not inspect the source,
and leaves the reached state unchanged. -/
theorem acquireExtremum_runes (kind : ExtremumKind) (ordinal : Bool) (bytes : Array UInt8) (state : State) :
    acquireExtremum kind (.iterable (.stringCodepoints ordinal bytes)) state =
      .ok (none, .runes ordinal ⟨⟨bytes⟩, 0⟩) state := rfl

/-- At the cap only EOF matters. The next byte is not decoded and no key is
called, even if the next item would have faulted. -/
theorem scanExtremum_rune_limit (kind : ExtremumKind) (key : Lists.Value → Meaning Lists.Value)
    (ordinal : Bool) (cursor : RuneCursor) (best : Option Candidate) (state : State) :
    scanExtremum kind key 0 (.runes ordinal cursor) best state =
      if cursor.source.size ≤ cursor.offset then finishExtremum kind best state
      else .error (.extremumWorkLimit kind extremumBudget) state := by
  by_cases ended : cursor.source.size ≤ cursor.offset <;>
    simp [scanExtremum, SequentialCursor.exhausted, ended] <;> rfl

end Silmaril.Languages.Starlark.Functions.Builtins
