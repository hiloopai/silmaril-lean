module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.RC11.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic

open Core Core.Dynamics Preexec WitnessSmt RankedReplay
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}

/-- The repository's pinned Preexec witness script, with activity and scalar
value facts specialized before emission. Only RF selectors and clocks are SMT
variables here; this is neither the local cut script nor an upstream script. -/
def Checked.script (g : Checked a l tid) : Silmaril.Logic.Smt.Script :=
  g.metadata.script (valuation a)

/-- Explicit finite valuation using the pinned lift's chosen selectors and clocks. -/
def Checked.liftModel (g : Checked a l tid) (w : Choices (a.rows.length+1)) : Silmaril.Logic.Smt.Model :=
  WitnessSmt.encode (g.lift w)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic
