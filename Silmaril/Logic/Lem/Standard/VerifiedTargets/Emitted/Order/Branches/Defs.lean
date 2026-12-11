module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.Defs
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order.Thms

/-! # Native equations of both ordering eliminators -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order
open Core
open scoped Core

/-- Bind the three branch arguments in LT, EQ, GT order. -/
def law (isa generated : Bool) (o : Ordering) : Branch fragment :=
  let tag := Term.global (ref (.tag o))
  ⟨branches,
    .lam (.lam (.lam (
      if generated then lem_app% (.global (ref .cases)) [tag, .var 2, .var 1, .var 0]
      else if isa then lem_app% (.global (ref .last)) [.var 2, .var 1, .var 0, tag]
      else lem_app% (.global (ref .first)) [tag, .var 2, .var 1, .var 0]))),
    .lam (.lam (.lam (match o with | .lt => .var 2 | .eq => .var 1 | .gt => .var 0)))⟩

def equations (isa : Bool) :=
  [false, true].flatMap fun gen => [Ordering.lt, .eq, .gt].map (law isa gen)

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Order
