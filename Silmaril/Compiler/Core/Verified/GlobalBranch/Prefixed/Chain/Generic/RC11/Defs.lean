module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Lift.Defs
public import Silmaril.Cerberus.Bmc.Cat.RC11.Forward.Defs
public import Silmaril.Cerberus.Bmc.Cat.RC11.OrderedSlot.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic

open Core Core.Dynamics Preexec WitnessSmt RankedReplay
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}

/-- The same pinned checker environment for arbitrary pinned choices. -/
def Checked.candidateEnv (g : Checked a l tid) (z : Choices (ids (preexec a l tid)).length) (display : Bool) :
    Cat.Env (ids (preexec a l tid)).length :=
  (g.candidate z).envForRC11 (preexec a l tid) (valuation a) display

/-- The environment of the actual pinned checker on the lifted candidate.
The display flag affects only the visibility mask, not the check universe. -/
def Checked.liftEnv (g : Checked a l tid) (w : Choices (a.rows.length+1)) (display : Bool) :
    Cat.Env (ids (preexec a l tid)).length :=
  g.candidateEnv (g.lift w) display

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic
