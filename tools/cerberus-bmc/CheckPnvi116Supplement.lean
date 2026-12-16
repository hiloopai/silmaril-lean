import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi116Supplement.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay Scoped.Pnvi116Supplement

private def witness : Model := diagnostic {
  carrier := fun _ => Unit
  denote := fun _ _ => ()
  atom := fun _ => False
  loaded := fun _ => .specified 0
  integer := fun _ => 0
  getUnspecifiedInt := fun _ => 0
  pnviAddress := fun t => if t == upper then 3 else if t == eventAddress then 1 else 0
  pnvi := fun t => if t == named then .allocated 1 1 else .null }

example : eval witness installed ∧ ¬ eval witness step127 ∧ ¬ eval witness step128 := by
  change ((3 : Int) = 3) ∧ ¬ (((3 : Int) = 3) ↔ ((3 : Int) = 4)) ∧
    ¬ (((3 : Int) = 4) ↔ ((3 : Int) = 3))
  decide

example : eval witness (compares named) ∧ ¬ eval witness step115 := by
  change ((1 : Int) = 1) ∧ ¬ (((1 : Int) = 1) ↔ ((1 : Int) = 0))
  decide

def main (args : List String) : IO UInt32 := do
  let [dag,asserted,prefixWire,full,sidecar,s115,s127,s128] := args
    | IO.eprintln "usage: CheckPnvi116Supplement DAG ASSERTED PREFIX FULL ATTRIBUTION ONLY115 ONLY127 ONLY128"; return 2
  let d ← IO.FS.readBinFile dag
  let a ← IO.FS.readBinFile asserted
  let w ← IO.FS.readBinFile prefixWire
  let f ← IO.FS.readBinFile full
  let some r := Scoped.validate d a w
    | IO.eprintln "rejected checked prefix"; return 1
  let some l := attach r w f (← IO.FS.readBinFile sidecar)
    | IO.eprintln "rejected supplemental attachment"; return 1
  for rejected in [s115,s127,s128,full] do
    unless (Scoped.validate d a (← IO.FS.readBinFile rejected)).isNone do
      IO.eprintln "unsupported diagnostic admitted as native"; return 1
  let _ := computed123 l
  let _ := computed122 l
  let _ := computed118 l
  let _ := computed120 l
  let _ := computed116 l
  IO.println "native rejection preserved at 115/127/128; exact countermodel keeps 114 and 126 true"
  IO.println "conditional only: 123/122/120 [412,172,173]; 118 [407,173]; 116 [407,173,412,172]"
  return 0
