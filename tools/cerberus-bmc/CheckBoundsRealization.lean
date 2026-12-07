import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Bounds.Realization.Thms

open Silmaril.Logic.Smt.Uflia
open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC
open TypedOr TypedOr.Bounds TypedOr.Bounds.Realization

private def carriers : Carriers String where
  user tag := if tag = "Ptr_PNVI" then Body1.Pointer Int else Int
  nonempty tag := by
    by_cases h : tag = "Ptr_PNVI"
    · simp [h]; exact ⟨.null⟩
    · simp [h]; exact ⟨(0 : Int)⟩

private def exampleModel : Model Signature where
  carriers := carriers
  operation := by
    intro n inputs output d args
    cases d with
    | pointerDecl _ => exact (show Body1.Pointer Int from .null)
    | addressDecl => exact (args 0).address (fun p => if p.isNull then (5 : Int) else (9 : Int))
    | indexDecl => exact args 0
    | provDecl => exact (args 0).provenance (fun p => if p.isNull then 4 else 10)
    | testerDecl => exact (args 0).isNull
    | minDecl => exact args 0
    | maxDecl => exact args 0 + 2
    | addressCtorDecl => exact args 0
    | allocatedCtorDecl => exact (show Body1.Pointer Int from .allocated (args 0) (args 1))
    | nullCtorDecl => exact (show Body1.Pointer Int from .null)
    | fnCtorDecl => exact (show Body1.Pointer Int from .fn)

private def coherent : Datatype exampleModel where
  pointer := Equiv.refl _
  address := Equiv.refl _
  addressCtor _ := rfl
  allocatedCtor _ _ := rfl
  nullCtor := rfl
  fnCtor := rfl
  index_law _ := rfl
  addr_allocated _ _ := rfl
  prov_allocated _ _ := rfl
  null_law _ := rfl

private abbrev projection := Realization.project exampleModel coherent
-- Obtain opposite results from the distinct UFs without assuming allocation
-- and while reading the same two off-constructor selector values.
example : predicate projection .lower "h5f3530395f353131213732" := by change (4 : Int) ≤ 5; decide
example : ¬ predicate projection .upper "h5f3530395f353131213732" := by change ¬ (6 : Int) ≤ 5; decide

def main (args : List String) : IO UInt32 := do
  let [dag,asserted] := args | IO.eprintln "usage: CheckBoundsRealization DAG ASSERTED"; return 2
  let some p := decodeLinked true (← IO.FS.readBinFile dag)
    | IO.eprintln "rejected DAG"; return 1
  let some a := Asserted.decode (← IO.FS.readBinFile asserted)
    | IO.eprintln "rejected asserted section"; return 1
  if !Asserted.check p a then IO.eprintln "rejected asserted link"; return 1
  let some _ := checkSlot p | IO.eprintln "rejected slot 1315 wrapper"; return 1
  let pairs := [(7513,7515),(7524,7526),(7537,7539),(7552,7554),(7565,7567)]
  for (site,(lower,upper)) in pairs.zipIdx.map (fun (p,i) => (i,p)) do
    let some b := checkPair p lower upper
      | IO.eprintln s!"rejected wired pair {lower}/{upper}"; return 1
    let some lo := linkSite b.lo | IO.eprintln s!"unknown exact pointer site for {lower}"; return 1
    let some hi := linkSite b.hi | IO.eprintln s!"unknown exact pointer site for {upper}"; return 1
    if lo.site.val != site || hi.site.val != site then
      IO.eprintln s!"different exact pointer site for {lower}/{upper}"; return 1
    IO.println s!"refs {lower}/{upper}: site {site}, exact declaration {rawName lo.site}"
  return 0
