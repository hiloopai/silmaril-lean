module

public import Silmaril.Logic.Smt.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Staged.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Guard.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.ExecutionV1.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Staged.Defs
meta import Silmaril.Cerberus.Bmc.WitnessSmt.Staged.Defs
meta import Silmaril.Compiler.Core.Verified.GlobalBranch.Guard.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.ExecutionV1.Defs
meta import Silmaril.Cerberus.Bmc.GenericExtraction.Cached.Defs

namespace Silmaril.Tests.Cerberus.BmcGlobalBranch

open Silmaril.Cerberus Bmc Bmc.GlobalScalarInit Preexec
open Branch
open BodyRead.Smt.Staged.ExecutionV1 (compareExtraction decode)
open Silmaril.Logic.Smt

private def source := include_str "fixtures/global-reader-branch-typed-v1.sexp"

/-- Local initializer observations, independently checked against the typed global.
Neither the branch operands nor their order are supplied here. -/
private def observations : Observations := ⟨20,21,6,⟨104⟩,4,4,-2147483648,2147483647,some 17⟩

private def selected : Option (TypedBranch.Capture × Shape) := do
  let captured ← TypedBranch.decode source
  let shape ← captured.prepare observations 22
  return (captured, shape)

private def malformed : List String := [
  source.replace "($bmc_typed_branch 1" "($bmc_typed_branch 2",
  source.replace "(End " "(Eunseq ",
  source.replace "(PEsym (Symbol ($str \"12a4a8b95f573cba0ba5597d7def89b1\") 504 (SD_None)))"
    "(PEsym (Symbol ($str \"12a4a8b95f573cba0ba5597d7def89b1\") 502 (SD_None)))",
  source.replace "(Paction (Neg)" "(Paction (Pos)",
  source.replace " 4 (SD_Id ($str \"conv_int\"))" " 7 (SD_Id ($str \"conv_int\"))"]

/-- Change the comparison literal, not the earlier initializer literal. -/
private def falseArmSource : Option String :=
  match source.splitOn "($iv 17)" with
  | [a, b, c] => some (a ++ "($iv 17)" ++ b ++ "($iv 18)" ++ c)
  | _ => none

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

private def rejectsInCat (why : String) (s : Shape) (w : WitnessSmt.Choices Rows) : IO Unit := do
  let some v := s.recover w | throw (IO.userError s!"{why}: source payloads")
  unless checked s v w do throw (IO.userError s!"{why}: should pass base checks")
  let .ok .inconsistent := GenericExtraction.Cached.extract s.preexec v (s.candidate 4 v w) false
    | throw (IO.userError s!"{why}: should fail pinned CAT")

private def regression : IO Unit := do
  let some (captured, s) := selected | throw (IO.userError "typed branch selection")
  let some erased := captured.erase | throw (IO.userError "selected branch erasure")
  unless (TypedBranch.Guard.selectPrefix erased).isSome do throw (IO.userError "selected guard prefix")
  let body := captured.reader.body 22
  let g := s.global
  unless [body.guard.path, body.yes.path, body.no.path, body.result.path] ==
      [[0,0,0,0,0,0,0,0,1], [0,0,1,1,0,0,0,1,0], [0,0,1,1,1,0,0,1,0], [0,1,0,0,0,1]] do
    throw (IO.userError "unexpected typed Core effect paths")
  unless malformed.all (fun input => input != source && (TypedBranch.decode input).isNone) &&
      (TypedProfile.decode source).isNone &&
      (TypedBranch.decode (include_str "fixtures/global-reader-typed-v1.sexp")).isNone &&
      ((TypedBranch.decode (source.replace "($iv 31)" "($iv 2147483648)")).bind
        (fun c => c.prepare observations 22)).isNone do
    throw (IO.userError "invalid typed alternative or profile admitted")
  unless (prepare g {body with no := {body.no with id := body.yes.id}}).isNone &&
      (prepare g {body with no := {body.no with path := body.yes.path}}).isNone &&
      (prepare g {body with noValue := 2147483648}).isNone do
    throw (IO.userError "malformed inactive arm was admitted")
  unless ids s.preexec == [20,21,22,23,24,25] && (s.source 4).order.contains (20,21) &&
      s.preexec.actions.map (fun a => a.polarity) == [.pos, .pos, .neg, .neg, .pos] do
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
  let some other := falseArmSource.bind TypedBranch.decode |>.bind (fun c => c.prepare observations 22)
    | throw (IO.userError "alternate typed comparison")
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
  rejectsInCat "future true-arm source" future (witness 3 3)
  let some futureOther := prepare other.global {other.body with noValue := v'.guard}
    | throw (IO.userError "false-arm future read fixture")
  rejectsInCat "future false-arm source" futureOther (witness 4 4)
  rejectsInCat "true-arm stale result" s (witness 1 1)
  rejectsInCat "false-arm stale result" other (witness 1 1)
  let backward (w : WitnessSmt.Choices Rows) : WitnessSmt.Choices Rows :=
    {w with clock := fun i => if i == 1 then 5 else w.clock i}
  rejectsInCat "true-arm backward coherence" s (backward w)
  rejectsInCat "false-arm backward coherence" other (backward w')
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
  let (_, s) ← selected
  let family ← (Staged.compile s 4).toOption
  return (Staged.readCases s).attach.map fun ⟨v, hv⟩ =>
    ⟨s!"{v.guard}/{v.result}", Staged.script (family v hv), fun m _ => compareModel s v m⟩

end Silmaril.Tests.Cerberus.BmcGlobalBranch
