import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC
open TypedOr TypedOr.Bounds

private def totalCase (p : Body1.Pointer Int) : PNVI :=
  ⟨fun _ => p, (fun | .null => 4 | _ => 10), (fun | .null => 5 | _ => 9), id, (· + 2)⟩

-- The null and function constructors use shared off-fields: neither is
-- treated as allocated and the lower/upper UFs must remain distinct.
example : predicate (totalCase .null) .lower "x" := by change (4 : Int) ≤ 5; decide
example : ¬ predicate (totalCase .null) .upper "x" := by change ¬ (6 : Int) ≤ 5; decide
example : ¬ predicate (totalCase .fn) .lower "x" := by change ¬ (10 : Int) ≤ 9; decide
example : predicate (totalCase (.allocated 3 8)) .upper "x" := by change (5 : Int) ≤ 8; decide

def main (args : List String) : IO UInt32 := do
  let [dag,asserted] := args | IO.eprintln "usage: CheckSlotBounds DAG ASSERTED"; return 2
  let some p := decodeLinked true (← IO.FS.readBinFile dag)
    | IO.eprintln "rejected DAG"; return 1
  let some a := Asserted.decode (← IO.FS.readBinFile asserted)
    | IO.eprintln "rejected asserted section"; return 1
  if !Asserted.check p a then IO.eprintln "rejected asserted link"; return 1
  let some slot := checkSlot p | IO.eprintln "rejected slot 1315 wrapper"; return 1
  for (lower,upper) in [(7513,7515),(7524,7526),(7537,7539),(7552,7554),(7565,7567)] do
    let some b := checkPair p lower upper
      | IO.eprintln s!"rejected wired pair {lower}/{upper}"; return 1
    IO.println s!"lower {repr b.lo.refs}; upper {repr b.hi.refs}"
  IO.println s!"slot 1315/ref {slot.root}, tracker/ref {p.tracker}, {slot.items.length} payload children; 10 linked comparisons"
  return 0
