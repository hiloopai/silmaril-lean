module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt

open Skeleton Core Core.Dynamics Preexec PreexecCat WitnessSmt
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {g : Checked a l tid} {u : Upstream} {es : List Emission}

/-- Compare one supplied local RF selector with the captured `rf_inv` value
for an active read. On success return the selected installed action ID. The
Event term and readout value are in the same pre-block term table. This does
not establish local witness validity or agreement on other fields. -/
@[expose] def Sample.readFromSelector {k : Static g u es} {pm : Projected.Capture} {r : Enumerator.Capture}
    {cat : CatSource.Capture} {deps : Dependencies.Capture} {n : Nat}
    (s : Sample k pm r cat deps n) (choices : Choices (ids (preexec a l tid)).length)
    (read : Vertex (preexec a l tid)) : Option Nat := do
  let readId ← k.upstreamId read
  let selectedId ← k.upstreamId (choices.rf read)
  let e := s.execution
  let target ← e.source readId
  let selected ← e.source selectedId
  let observed ← e.readout readId "rf-inv"
  if target.read && !selected.read && Projected.truth e target.guardValue == some true &&
      Projected.truth e selected.guardValue == some true &&
      Projected.fieldOk e target "rf-inv" observed && observed.value == selected.event then
    some selectedId
  else none

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt
