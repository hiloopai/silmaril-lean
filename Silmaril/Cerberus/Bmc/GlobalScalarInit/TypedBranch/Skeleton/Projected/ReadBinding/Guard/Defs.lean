module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.ReadBinding.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardBinding.Semantics.Decision.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected

open ExactRf.Semantics
open GuardBinding.Semantics.Decision (lv Bounds InRange)

/-- Pointwise premises for the pinned branch motif: the actual queued
conversion/comparison bindings and the three relevant Common assertions.
Initial allocation, RF choice, and production of the valuation are separate. -/
structure GuardPremises (c : ExactRf.Capture) (g : GuardBinding.Capture)
    (v : Valuation) (lo hi cmp z : Int) : Prop where
  scope : GuardBinding.Semantics.Decision.Matches g cmp (lv (readValueName 0))
  queued : GuardBinding.Semantics.Holds v.guard g
  bounds : Bounds v.guard lo hi
  low : lo ≤ 0
  high : 1 ≤ hi
  compared : InRange lo hi cmp
  inRange : InRange lo hi z
  specified : primitive v 0 = .specified z
  valueShape : checkTerm c "rval" (readEvent 0) (valueClause 0) = true
  valueSat : evalTerm v c "rval" (readEvent 0) = some (.bool true)
  yesShape : checkTerm c "guard" 3 (guardClause 3) = true
  yesSat : evalTerm v c "guard" 3 = some (.bool true)
  noShape : checkTerm c "guard" 4 (guardClause 4) = true
  noSat : evalTerm v c "guard" 4 = some (.bool true)

open ExactRf (matchesTree)

/-- The actual projected guard term is the guard accessor of the Event at
this source row. It need not have a reported guard value. -/
structure EventGuardBinding (e : Execution) (i : Event) where
  source : Source
  sourceAt : e.source i.val = some source
  eventTerm : matchesTree e.ast 39 source.event (ev i) = true
  guardTerm : matchesAst e source.guardTerm (ExactRf.guard source.eventRef) = true

def bindEventGuard (e : Execution) (i : Event) : Option (EventGuardBinding e i) := do
  let ⟨s,hs⟩ ← (e.source i.val).attach
  if h : matchesTree e.ast 39 s.event (ev i) = true ∧
      matchesAst e s.guardTerm (ExactRf.guard s.eventRef) = true then
    some ⟨s,hs,h.1,h.2⟩
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected
