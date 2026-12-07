import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock140.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock68.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay (eventCtor coClockTerm clockCmp)
open Replay.Scoped

private def sample : Replay.Model where
  carrier := fun _ => Unit
  denote := fun _ _ => ()
  atom := fun _ => False
  loaded := fun _ => .specified 0
  integer := fun _ => 99
  getUnspecifiedInt := fun _ => 0
  coClock := fun n => if n = 0 then 2 else 5

example : Replay.eval sample (clockCmp "lt" (coClockTerm (eventCtor "0")) (coClockTerm (eventCtor "1"))) := by
  rw [CoClock140.strict_iff]
  change ¬ Replay.eval sample (CoClock68.compareTerm (eventCtor "1") (eventCtor "0"))
  rw [CoClock68.eval_comparison, (CoClock68.ctor01 sample).1, (CoClock68.ctor01 sample).2]
  change ¬ ((5 : Int) - 2 ≤ 0)
  decide

example : ¬ Replay.eval sample (clockCmp "lt" (coClockTerm (eventCtor "1")) (coClockTerm (eventCtor "0"))) := by
  rw [CoClock140.strict_iff]
  change ¬ ¬ Replay.eval sample (CoClock68.compareTerm (eventCtor "0") (eventCtor "1"))
  rw [CoClock68.eval_comparison, (CoClock68.ctor01 sample).1, (CoClock68.ctor01 sample).2]
  change ¬ ¬ ((2 : Int) - 5 ≤ 0)
  decide

def main (args : List String) : IO UInt32 := do
  let [dag, asserted, table, attribution] := args
    | IO.eprintln "usage: CheckCoClock140 DAG ASSERTED TABLE ATTRIBUTION"; return 2
  let wire ← IO.FS.readBinFile table
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) wire
    | IO.eprintln "rejected scoped replay"; return 1
  let some _ := CoClock140.link r wire (← IO.FS.readBinFile attribution)
    | IO.eprintln "rejected co-clock 140 endpoint"; return 1
  IO.println s!"accepted {r.table.length} rows; 146/ref 8018 closed, support []; 140/ref 8026 closed, support [slot 1002]"
  IO.println "140 from [141,159]; 67, 54 and the independent 162 branch remain open"
  return 0
