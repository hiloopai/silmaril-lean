import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock68.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay (eventCtor)
open Replay.Scoped

private def sample : Replay.Model where
  carrier := fun _ => Unit
  denote := fun _ _ => ()
  atom := fun _ => True
  loaded := fun _ => .specified 0
  integer := fun _ => 99
  getUnspecifiedInt := fun _ => 0
  coClock := fun n => if n = 0 then 2 else 5

-- The arbitrary atom and integer fallbacks cannot witness this test.
example : ¬ Replay.eval sample (CoClock68.compareTerm (eventCtor "1") (eventCtor "0")) := by
  rw [CoClock68.eval_comparison, (CoClock68.ctor01 sample).1, (CoClock68.ctor01 sample).2]
  change ¬ ((5 : Int) - 2 ≤ 0)
  decide

example : Replay.eval sample (CoClock68.compareTerm (eventCtor "0") (eventCtor "1")) := by
  rw [CoClock68.eval_comparison, (CoClock68.ctor01 sample).1, (CoClock68.ctor01 sample).2]
  change (2 : Int) - 5 ≤ 0
  decide

def main (args : List String) : IO UInt32 := do
  let [dag, asserted, table, attribution] := args
    | IO.eprintln "usage: CheckCoClock68 DAG ASSERTED TABLE ATTRIBUTION"; return 2
  let wire ← IO.FS.readBinFile table
  let some r := validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) wire
    | IO.eprintln "rejected scoped replay"; return 1
  let some _ := CoClock68.link r wire (← IO.FS.readBinFile attribution)
    | IO.eprintln "rejected co-clock endpoint"; return 1
  IO.println s!"accepted {r.table.length} rows; 68/ref 8006 and 71/ref 8008 are closed with support []"
  IO.println "shared atom 8001 is co_clk(ref 667) - co_clk(ref 670) <= 0; 54 and 162 remain open"
  return 0
