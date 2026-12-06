module

meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Check.Thms

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch TypedBranch.Skeleton
open GuardBinding.Semantics.Decision (wireName)

private meta def fixture (suffix : String) := IO.FS.readFile
  s!"tests/cerberus/fixtures/global-reader-branch-{suffix}-v1.sexp"

#eval show IO Unit from do
  let some a := Admission.decode (← fixture "admission") | throw (IO.userError "admission")
  let some s := a.slices.head? | throw (IO.userError "slice")
  let some e := Enumerator.decode (← fixture "enumerator") | throw (IO.userError "enum")
  let some it := e.iterations.head? | throw (IO.userError "iteration")
  let some p := Projected.decode (← fixture "projected") | throw (IO.userError "projection")
  let some g := p.executions.head? | throw (IO.userError "graph")
  let some ret := ReturnJoin.decode (← fixture "return") >>= (·.slices.head?) | throw (IO.userError "return")
  let some cat := CatSource.decode (← fixture "cat-source") | throw (IO.userError "CAT")
  let some guard := GuardBinding.decode (← fixture "guard") | throw (IO.userError "guard")
  let some bounds := TargetBounds.decode (← fixture "bounds") | throw (IO.userError "bounds")
  let some pointer := PointerSupport.decode (← fixture "pointer") | throw (IO.userError "pointer")
  let some location := SameLocation.decode (← fixture "same-loc") | throw (IO.userError "location")
  let some write := WritePayload.decode (← fixture "write-payload") | throw (IO.userError "write")
  let some rf := ExactRf.decode (← fixture "exact-rf") | throw (IO.userError "RF")
  let inp : Admission.Inputs := ⟨guard,bounds,pointer,location,write,rf,cat,ret,g⟩
  let some table := Admission.check s e it inp | throw (IO.userError "shared admission")
  unless (ReturnJoin.core ret).isSome &&
    ReturnJoin.eval table.valuation ret ret.original == some (.loadedInt (.specified 23)) do
    throw (IO.userError "original return in the admitted valuation")
  let some target := s.cells.find? (fun c => (s.ast.app c.term).any fun (d,_) =>
    d.name == wireName "hb!177" && match c.observed with
      | some (args,result) => args.mapM (Admission.groundValue s.ast) == some (Admission.twoEvents 1 2) &&
        Admission.groundValue s.ast result == some (.bool true)
      | _ => false) | throw (IO.userError "hb cell")
  let some falseRef := s.ast.terms.findIdx? (fun n => match n with
    | .app d [] => (s.ast.decls[d]?).any (·.op == "false") | _ => false) |
    throw (IO.userError "false value")
  let flip := {s with cells := s.cells.map fun c =>
    if c.term == target.term then {c with observed := c.observed.map (fun (args,_) => (args,falseRef))} else c}
  let some mask := Admission.certifiedTable flip | throw (IO.userError "changed CAT bit should decode")
  unless ReturnJoin.satisfied mask.valuation ret && ReturnJoin.checkReadouts mask.valuation ret &&
      Admission.agreesGraph mask g && !(CatSource.Semantics.checkHolds mask.valuation cat) &&
      (Admission.check flip e it inp).isNone do
    throw (IO.userError "preserving return 23 does not preserve the exact CAT slice")
  let missing := {s with cells := s.cells.filter (·.term != target.term)}
  let unobserved := {s with cells := s.cells.map (fun c =>
    if c.term == target.term then {c with observed := none} else c)}
  unless (Admission.check missing e it inp).isNone && (Admission.check unobserved e it inp).isNone do
    throw (IO.userError "missing relevant CAT cell")
  let conflict := Admission.Table.insert table ⟨wireName "hb!177",Admission.twoEvents 1 2⟩ (.value (.bool false))
  unless conflict.isNone do throw (IO.userError "conflicting overlap was overwritten")
  -- Change an overlapping return-side observation that does not select the
  -- in-range arm. This must fail agreement rather than overwrite the table.
  let some truth := ret.ast.terms.findIdx? (fun n => match n with
    | .app d [] => (ret.ast.decls[d]?).any (·.op == "true") | _ => false) |
    throw (IO.userError "return true value")
  let ret' := {ret with constants := ret.constants.map fun (k,v) =>
    if (ret.ast.app k).any (fun (d,_) => d.name == wireName GuardBinding.Semantics.Decision.unsignedName)
    then (k,truth) else (k,v)}
  unless ReturnJoin.satisfied table.valuation ret' &&
      (Admission.check s e it {inp with ret := ret'}).isNone do
    throw (IO.userError "mismatched sidecar observation was not rejected")
