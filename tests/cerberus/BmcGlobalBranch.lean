module

public import Silmaril.Logic.Smt.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Staged.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedProfile.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.ExecutionV1.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Staged.Defs
meta import Silmaril.Cerberus.Bmc.WitnessSmt.Staged.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedProfile.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.ExecutionV1.Defs
meta import Silmaril.Cerberus.Bmc.GenericExtraction.Cached.Defs

namespace Silmaril.Tests.Cerberus.BmcGlobalBranch

open Silmaril.Cerberus Bmc Bmc.GlobalScalarInit Preexec
open Branch
open BodyRead.Smt.Staged.ExecutionV1 (compareExtraction decode)
open Silmaril.Logic.Smt

/-- Paths in the admitted normalized shape, not a typed branch capture. The
initializer does use the separately captured and selected typed declaration. -/
private def body : Branch.Body :=
  ⟨⟨22,[0,0]⟩, ⟨23,[0,1,0]⟩, ⟨24,[0,1,1]⟩, ⟨25,[1]⟩, 17, 23, 31⟩

private def selectedGlobal : Option Projected := do
  let typed ← TypedProfile.decode (include_str "fixtures/global-reader-typed-v1.sexp")
  project typed.file typed.converter ⟨20,21,6,⟨104⟩,4,4,-2147483648,2147483647,some 17⟩

private def witness (first last : Fin Rows) : WitnessSmt.Choices Rows :=
  ⟨fun i => if i == ReadSite.guard.index then first else if i == ReadSite.result.index then last else i,
    fun i => i.val⟩

private def checked (s : Shape) (v : ReadValues) (w : WitnessSmt.Choices Rows) : Bool :=
  let x := s.fixed 4 v
  (x.witness w).check x.active x.initial

private def compareUpstream (s : Shape) (v : ReadValues) (w : WitnessSmt.Choices Rows) : Except String Unit := do
  let up ← decode (include_str "fixtures/global-reader-branch-execution-v1.jsonl")
  compareExtraction s.preexec v (s.candidate 4 v w) (fun _ => s.global.span.base)
    (s.scalarValues v) up ⟨[(0,20),(1,21),(2,22),(3,23),(5,25)], [(0,4)]⟩ v.result

private def checkStaged (s : Shape) (v : ReadValues) : IO Unit := do
  let .ok family := Staged.compile s 4 | throw (IO.userError "staged family failed to compile")
  unless (Staged.readCases s).length == 9 do throw (IO.userError "expected nine value cases")
  if hv : v ∈ Staged.readCases s then
    let sc := Staged.script (family v hv)
    unless sc.wellFormed && (sc.decls.take (Rows + Rows)) == WitnessSmt.declarations Rows do
      throw (IO.userError "staged script or witness declaration prefix")
  else throw (IO.userError "accepted read values not enumerated")

private def regression : IO Unit := do
  let some g := selectedGlobal | throw (IO.userError "typed initializer selection")
  let some s := prepare g body | throw (IO.userError "admitted branch rejected")
  unless (prepare g {body with no := {body.no with id := body.yes.id}}).isNone &&
      (prepare g {body with no := {body.no with path := body.yes.path}}).isNone &&
      (prepare g {body with noValue := 2147483648}).isNone do
    throw (IO.userError "malformed inactive arm was admitted")
  unless ids s.preexec == [20,21,22,23,24,25] && (s.source 4).order.contains (20,21) do
    throw (IO.userError "carrier or raw initializer edge")
  unless s.preexec.po == [(21,25),(21,24),(21,23),(21,22),(24,25),(23,25),(22,25),(22,24),(22,23)] &&
      s.preexec.ctrl == [(22,24),(22,23)] do
    throw (IO.userError "raw order or control dependency")
  let w := witness 1 3
  let some v := s.recover w | throw (IO.userError "recovering selected payloads")
  unless v.guard == 17 && v.result == 23 && checked s v w && !activeB s.preexec v 24 do
    throw (IO.userError "readback, witness or inactive false arm")
  unless !(checked s v (witness 0 3)) && !(checked s v (witness 1 4)) &&
      !(checked s {v with result := v.guard} w) do
    throw (IO.userError "unchecked initial/inactive source or bogus payload")
  let some other := prepare g {body with compare := 18} | throw (IO.userError "alternate comparison")
  let w' := witness 1 4
  let some v' := other.recover w' | throw (IO.userError "readback of false arm")
  unless v'.result == 31 && checked other v' w' && !activeB other.preexec v' 23 &&
      diagnosticB other.preexec other.preexec.po v' (fun _ => true) ==
        [(21,25),(21,24),(21,22),(24,25),(22,25),(22,24)] do
    throw (IO.userError "false-arm activity or order")
  let .ok (.execution alternateView) := GenericExtraction.Cached.extract other.preexec v'
      (other.candidate 4 v' w') false | throw (IO.userError "the false arm did not pass CAT")
  unless alternateView.witness.rf == [(21,22),(24,25)] && alternateView.raceFree do
    throw (IO.userError "false-arm RF or race check")
  -- A matching value and an active source are not sufficient: a future-arm
  -- source for the guard creates a cycle that must be rejected by pinned CAT.
  let some future := prepare g {body with yesValue := body.compare} | throw (IO.userError "future read fixture")
  let fw := witness 3 3
  let some fv := future.recover fw | throw (IO.userError "future read payload")
  unless checked future fv fw do throw (IO.userError "future read should reach CAT")
  let .ok .inconsistent := GenericExtraction.Cached.extract future.preexec fv
      (future.candidate 4 fv fw) false | throw (IO.userError "future read should fail CAT")
  checkStaged s v
  -- Read the expected graph only after constructing the candidate and values.
  if let .error e := compareUpstream s v w then throw (IO.userError s!"pre-render branch graph: {e}")

#eval regression

private def compareModel (s : Shape) (v : ReadValues) (m : Model) : Except String Unit := do
  let check := fun (i : Fin Rows) =>
    let z := WitnessSmt.readInt m (WitnessSmt.name i.val)
    decide (0 ≤ z ∧ z < Rows)
  if h : (List.finRange Rows).all check = true then
    have hr : @WitnessSmt.InRange Rows m := fun i =>
      of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
    let w := WitnessSmt.decode m hr
    unless s.recover w == some v do throw "read values were not recovered from the same selectors"
    compareUpstream s v w
  else throw "selector range"

public structure SolverCase where
  label : String
  script : Script
  compare : (m : Model) → script.Holds m → Except String Unit

/-- Reuse the same shape and compare only after a solver reply has been checked.
No case is chosen from the reference witness. -/
public def solverCases : Option (List SolverCase) := do
  let g ← selectedGlobal
  let s ← prepare g body
  let family ← (Staged.compile s 4).toOption
  return (Staged.readCases s).attach.map fun ⟨v, hv⟩ =>
    ⟨s!"{v.guard}/{v.result}", Staged.script (family v hv), fun m _ => compareModel s v m⟩

end Silmaril.Tests.Cerberus.BmcGlobalBranch
