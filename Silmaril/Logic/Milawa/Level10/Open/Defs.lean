module

public import Silmaril.Logic.Milawa.Level10.Plan.Defs

@[expose] public section

namespace Silmaril.Milawa.Level10

open ClauseRewrite

/-- The source variable branch fails with an empty assumption database.
The lambda branch records the argument trace before beta and, unless it
stops at ONCE or a zero rlimit, the final variable trace. -/
def traceFor (betaMode : String) (rlimit : Nat) (lhs rhs : Term)
    (box : Hypbox) : Option Trace :=
  match lhs with
  | .var _ => some (.fail box lhs rhs true)
  | .lambda _ _ (.cons actual .nil) =>
    let arg := Trace.fail box actual actual false
    let congruence := Trace.lambdaEquivByArgs box lhs lhs true arg
    if betaMode = "NIL" then some congruence else
      let beta := Trace.betaReduction box lhs rhs true
      let first := Trace.transitivity box lhs rhs true congruence beta
      if rlimit = 0 || betaMode = "ONCE" then some first else
        some (.transitivity box lhs rhs true first (.fail box rhs rhs true))
  | _ => none

def takeStep (betaMode : String) (rlimit : Nat) (lhs : Term) (box : Hypbox) : Option Step := do
  let rhs ← variableBeta (betaMode != "NIL") lhs
  let trace ← traceFor betaMode rlimit lhs rhs box
  return ⟨⟨lhs, rhs, box⟩, trace⟩

def rewrite (world : World) (_theoryName : String) (original : List Term) :
    Option (List Term × List Step) :=
  if assumptionsDisabled world then
    scan (takeStep world.betamode world.rlimit) original [] []
  else none

end Silmaril.Milawa.Level10
