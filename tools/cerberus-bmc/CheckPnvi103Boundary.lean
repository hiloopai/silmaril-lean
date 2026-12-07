import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi94.Thms

open Silmaril.Logic.Smt (SE)
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
open Replay

private def ptr631 : SE := .list [pnviSort,.list [.atom "uf",.atom "x5f3530395f353131213732",.list [],pnviSort],.list []]
private def base625 : SE := .list [pnviAddrSort,.list [.atom "uf",.atom "x626173655f616464725f3121313338",.list [], pnviAddrSort],.list []]
private def addr1334 : SE := .list [pnviAddrSort,
  .list [.atom "uf",.atom "x6164647221313539",.list [eventSort],pnviAddrSort],.list [eventCtor "0"]]
private def left : SE := eqTerm pnviAddrSort addr1334 (pnviGetAddrTerm (pnviAllocatedTerm (intLitTerm "1") base625))
private def center : SE := eqTerm pnviAddrSort addr1334 (pnviGetAddrTerm ptr631)
private def right : SE := eqTerm pnviAddrSort addr1334 (pnviGetAddrTerm Scoped.Pnvi94.aliasTerm)
private def model : Replay.Model where
  carrier := fun _ => Unit
  denote := fun _ _ => ()
  atom := fun _ => False
  loaded := fun _ => .specified 0
  integer := fun _ => 0
  getUnspecifiedInt := fun _ => 0
  pnviAddress := fun _ => 0
  pnvi := fun t => if t == ptr631 then .allocated 1 1 else .null

example : eval model left := by change (0 : Int) = 0; rfl
example : ¬ eval model (eqTerm boolSort left center) := by
  change ¬ (((0 : Int) = 0) ↔ (0 : Int) = 1)
  decide
example : ¬ eval model (eqTerm boolSort center right) := by
  change ¬ (((0 : Int) = 1) ↔ (0 : Int) = 0)
  decide

def main (args : List String) : IO UInt32 := do
  let [dag,asserted,table] := args | return 2
  let some r := Scoped.validate (← IO.FS.readBinFile dag) (← IO.FS.readBinFile asserted) (← IO.FS.readBinFile table)
    | IO.eprintln "rejected prefix"; return 1
  unless meaning r.terms 1336 == some left && meaning r.terms 8098 == some center &&
    meaning r.terms 8100 == some right && meaning r.terms 8099 == some (eqTerm boolSort left center) &&
    meaning r.terms 8101 == some (eqTerm boolSort center right) do
    IO.eprintln "countermodel shape mismatch"; return 1
  IO.println "exact terms for 103/104 match the checked countermodel; 102 is true in that model"
  return 0
