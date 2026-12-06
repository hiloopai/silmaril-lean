module

meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Semantics.Thms
meta import tests.cerberus.BmcWritePayloadSemantics

open Silmaril.Cerberus.Bmc.GlobalScalarInit
open TypedBranch TypedBranch.Skeleton
open GuardBinding.Semantics.Decision (wireName)

private meta def fixture (suffix : String) :=
  IO.FS.readFile s!"tests/cerberus/fixtures/global-reader-branch-{suffix}-v1.sexp"

-- Only the selected return coordinates are admitted in this test. The
-- remaining coordinates of the environment are not an enumerator model.
private meta def seed : ReturnJoin.Valuation :=
  { rf := {
      write := CerberusBmcTest.sampleWrites 17 false false false
      inverse := fun _ => 0
      ty := fun _ => .other
      act := fun _ => false
      rval := fun _ => .other 0
      selectors := {
        wrongBase := fun _ => .other 0, wrongArray := fun _ => 0
        wrongIntPayload := fun _ => .specified 0, wrongPtrPayload := fun _ => 0
        ptrSpecified := fun _ => false, arraySpecified := fun _ => false
        specifiedArray := fun _ _ => .other 0, wrongArrayContents := fun _ _ => .other 0 } }
    relation := fun _ _ _ => false
    clock := fun _ _ => 0 }

#eval show IO Unit from do
  let some r := ReturnJoin.decode (← fixture "return") | throw (IO.userError "return slice")
  let some s := r.slices.head? | throw (IO.userError "return iteration")
  let some e := Enumerator.decode (← fixture "enumerator") | throw (IO.userError "enumerator slice")
  let some it := e.iterations.head? | throw (IO.userError "enumerator iteration")
  let some p := Projected.decode (← fixture "projected") | throw (IO.userError "projection slice")
  let some g := p.executions.head? | throw (IO.userError "projection iteration")
  let exact (s : ReturnJoin.Slice) := ReturnJoin.exact s && ReturnJoin.agrees s e it g && (ReturnJoin.core s).isSome
  unless exact s do throw (IO.userError "installed return constraints")
  let some v := ReturnJoin.admit seed s e it g | throw (IO.userError "admit selected slice")
  let satisfied (v : ReturnJoin.Valuation) := ReturnJoin.satisfied v s && ReturnJoin.checkReadouts v s
  unless satisfied v do throw (IO.userError "same valuation return slice")
  let g' := v.rf.guard
  let withLoaded (k : String) (val : GuardBinding.Semantics.Loaded) :=
    let guard := {g' with loaded := fun n => if n == wireName k then val else g'.loaded n}
    {v with rf := {v.rf with write := {v.rf.write with pnvi := {v.rf.pnvi with guard := guard}}}}
  unless !satisfied (withLoaded ReturnJoin.retName (.specified 17)) &&
      !satisfied (withLoaded ReturnJoin.inputName (.unspecified WritePayload.Semantics.signedInt)) &&
      !satisfied {v with rf := {v.rf with act := fun _ => false}} do
    throw (IO.userError "changed return value, constructor or guard accepted")
  let some (.app d [cond,yes,no]) := s.ast.terms[s.rhs]? | throw (IO.userError "return branch")
  let swapBranch := {s with ast := {s.ast with terms := s.ast.terms.set! s.rhs (.app d [cond,no,yes])}}
  let swapSlot := {s with slots := s.slots.map fun q =>
    if q.role == "return" && q.localIndex == 1 then {q with absolute := q.absolute - 1} else q}
  let wrongLoad := {s with primitive := s.input}
  let wrongSource := {s with original := s.primitive}
  let wrongResult := {s with extracted := s.rhs}
  for (tag, bad) in [("branch",swapBranch),("slot",swapSlot),("load source",wrongLoad),
      ("return source",wrongSource),("evaluated result",wrongResult)] do
    if exact bad then throw (IO.userError s!"changed {tag} accepted")
