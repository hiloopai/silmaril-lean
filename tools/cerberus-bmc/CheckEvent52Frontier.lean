import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event52.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay.Scoped

-- The unrestricted replay model can place this RF result outside the six constructors.
example (m : Replay.Model) : ¬ Event52.InRange {m with rfInv := fun _ => 6} := by
  rw [Event52.range_iff]
  change ¬ (6 : Nat) < 6
  decide

def main (args : List String) : IO UInt32 := do
  let [dag, asserted, table, attribution] := args
    | IO.eprintln "usage: CheckEvent52Frontier DAG ASSERTED TABLE ATTRIBUTION"; return 2
  let wire ← IO.FS.readBinFile table
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) wire
    | IO.eprintln "rejected scoped replay"; return 1
  let some _ := Event52.link r wire (← IO.FS.readBinFile attribution)
    | IO.eprintln "rejected Event-52 frontier"; return 1
  IO.println s!"accepted {r.table.length} rows, including closed reflection leaves 56/313/348 with support []"
  IO.println "52/ref 7614 and 53/ref 114 linked as frontier only, not accepted rows"
  IO.println "same operand 1022, local pairs [(310,7611),(344,7597),(345,7613)]; range and predecessors 54/311/346 remain premises"
  return 0
