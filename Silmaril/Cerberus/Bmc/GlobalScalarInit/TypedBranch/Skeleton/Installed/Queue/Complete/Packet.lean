module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete.Roots

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete
open Silmaril.Logic.Smt Packet Event

/-- Compare all three complete streams in order, before elaboration.
The closed truth proof does not depend on this executable input check. -/
def attached (ins gen ds : List SE) : Bool :=
  decide (ins = allRows.map Prod.snd ∧ ds = displayRows.map Prod.snd ∧ Ordered ins gen ds)

def Truth (ins : List SE) : Prop :=
  ∀ i : Fin 1714, ∃ r e, ins[i.val]? = some r ∧ resolve model r = some e ∧
    e.eval chosen .e0 .e0 = true

abbrev Values := List (Int × Loaded Int)
abbrev Matrix := List ((Int × Int) × Bool × Bool)

structure Sample where
  rows : List Row
  values : Values
  pairs : Matrix
  result : Loaded Int
  deriving DecidableEq

def sample (fs : Table) (c : Extension) : Option Sample := do
  let rows ← readout fs c
  let live := (events.zip rows).filter (·.2.cell.isSome)
  let values ← live.mapM fun (e,row) => do
    let op := if row.read then "rval!157" else "wval!156"
    let .base (.integer v) ← value fs c .payload (un op (ev e)) | none
    return (row.aid,v)
  let matrix ← (live.flatMap fun a => live.map (a,·)).mapM fun ((x,a),(y,b)) => do
    let same ← value fs c .bool (loc (ev x) (ev y))
    let rf ← value fs c .bool (Relations.rf (ev x) (ev y))
    return ((a.aid,b.aid),same,rf)
  return ⟨rows,values,matrix,← value fs c .lint (.atom resultName)⟩

def expected : Sample :=
  let live : List Int := [0,1,2,3,5,6]
  let matrix := live.flatMap fun i => live.map fun j =>
    ((i,j),true,[(2,3),(5,6)].contains (i,j))
  ⟨observed,[(0,.unspecified signedInt),(1,.specified 17),(2,.specified 18),
    (3,.specified 18),(5,.specified 31),(6,.specified 31)],matrix,.specified 31⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Installed.Queue.Complete
