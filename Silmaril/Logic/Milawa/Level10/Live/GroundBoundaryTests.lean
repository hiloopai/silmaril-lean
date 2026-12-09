module

import Silmaril.Logic.Milawa.ClauseRewrite.Live.Thms
import Silmaril.Logic.Milawa.ClauseRewrite.Live.GroundRuntime.Thms
import Silmaril.Logic.Milawa.Level9.Mixed.Thms
import Silmaril.Logic.Milawa.Level10.Mixed.Thms
import Silmaril.Logic.Milawa.Level10.Live.Fast.Thms
meta import Silmaril.Logic.Milawa.Level10.Mixed.Defs
meta import Silmaril.Logic.Milawa.Level9.Mixed.Defs
meta import Silmaril.Logic.Milawa.Level10.Live.Fast.Defs

namespace Silmaril.Milawa.Level10.Live.GroundBoundaryTests

open Level8 (literal truthTerm)
open Level10.Mixed
open ClauseRewrite.Live (Control)

private def top : Nat := 1073741823
private def sum (a b : Nat) : Term := Level8.binary "+" (.quote (.nat a)) (.quote (.nat b))
private def over := sum top 1
private def under := sum (top - 1) 1
private def world : World := { index := 1, depth := 1 }
private def ctx : Context :=
  { arities := [("NOT", 1), ("IF", 3), ("EQUAL", 2), ("IFF", 2), ("+", 2)]
    axioms := Wrapper.Source.axiomGates ++ [literal over, literal under]
    theorems := Wrapper.Source.theoremGates }

private def inherited8 : Level8.Mixed.Extras := .inherited (.inherited (.inherited .none))
private def leaf (f : Formula) : Core :=
  .node .axiom f [] (.inherited (.inherited inherited8))
private def plan (term : Term) (prime : List Term) : Live.Plan := ⟨⟨[term], prime, "DEFAULT", []⟩, none⟩
private def input (term : Term) (prime : List Term) (children : List Core)
    (selected : World := world) : Appeal :=
  ⟨"LEVEL10.PROOFP", literal term, [], some ⟨[], [selected],
    .node Wrapper.localMethod (literal term) children (.crewrite ⟨1, plan term prime⟩)⟩⟩
private def ctrl := Control.fromWorld ctx world "DEFAULT"

#guard worldsOk ctx [world]
#guard Live.Fast.sweep ctrl [under] [] [] == some ⟨true, [], []⟩
#guard proofp ctx (input under [] [])
#guard !(proofp ctx (input under [under] [leaf (literal under)]))
private theorem directOverflow (control : Control) (box : Level8.Hypbox)
    (depth : 0 < control.world.depth) (enabled : control.world.noexec.contains "+" = false)
    (spine : ClauseRewrite.Live.definitionSpine control.world control.ctx = true)
    (defs : Level8.Ground.definitionsGuard control.ctx = true)
    (arity : control.ctx.hasArity "+" 2 = true) :
    ClauseRewrite.Live.tryGround control box over true = none := by
  exact ClauseRewrite.Live.tryGround_quoted_add box top 1 true depth enabled spine defs arity

private theorem directRewrite (control : Control) (assms : ClauseRewrite.Live.Assumptions)
    (failed : ClauseRewrite.Live.tryGround control assms.box over true = none) :
    ClauseRewrite.Live.crewrite control assms control.world.rlimit control.world.blimit
      [] over true {} = none := by
  rw [ClauseRewrite.Live.crewrite.eq_def]
  change (ClauseRewrite.Live.tryGround control assms.box over true >>= _) = none
  rw [failed]
  rfl

private theorem directEvidence :
    Live.takeEvidence ctrl over ⟨[], []⟩ = none := by
  let empty : ClauseRewrite.Live.Assumptions := ⟨⟨[], []⟩, {}⟩
  have assumptions : ClauseRewrite.Live.Assumptions.fromBox ctrl.world ⟨[], []⟩ = some empty := rfl
  have rewriteFails := directRewrite ctrl empty
    (directOverflow ctrl empty.box (by decide) (by decide) (by decide) (by decide) (by decide))
  unfold Live.takeEvidence
  rw [assumptions]
  change (ClauseRewrite.Live.crewrite ctrl empty ctrl.world.rlimit ctrl.world.blimit
    [] over true {} >>= _) = none
  rw [rewriteFails]
  rfl

private theorem directFast : Live.Fast.sweep ctrl [over] [] [] = none := by
  rw [Live.Fast.sweep]
  change (do let evidence ← Live.takeEvidence ctrl over ⟨[], []⟩; _) = _
  rw [directEvidence]
  rfl

private theorem formerlyAcceptedRejected :
    proofp ctx (input over [over] [leaf (literal over)]) = false := by
  have sweepFails : Live.sweep ctrl [over] [] [] = none := by
    rw [Live.sweep]
    change (Live.takeEvidence ctrl over ⟨[], []⟩ >>= _) = none
    rw [directEvidence]
    rfl
  have computeFails : Live.compute (Level9.Mixed.worldContext ctx [world] 1)
      [world] 1 (plan over [over]) = none := by
    unfold Live.compute
    change (Live.sweep ctrl [over] [] [] >>= _) = none
    rw [sweepFails]
    rfl
  unfold proofp Wrapper.proofp Level9.Wrapper.proofpWithMethod
  simp only [input, coreChecks, checkTree, Level9.Mixed.Tree.checkTree, sourceStep, Wrapper.step,
    crewriteGuard, Live.claimsGuard, computeFails]
  rfl

#guard !(proofp ctx (input over [over] [leaf (literal over)]))
#guard !(proofp ctx (input over [] []))
#guard
  (Live.build ctx [world] 1 (plan under []) (literal under) []).any
    (fun witness => witness.claim == literal under && witness.checkTree ctx)

private def unary (name : String) (arg : Term) : Term := .call name (.cons arg .nil)
private def inc (arg : Term) := Level8.binary "+" arg (.quote (.nat 1))
private def x : Term := .var "X"
private def missing : Term := .call "MISSING" .nil
private def bad : Definition := ⟨"BAD", ["X"], inc x⟩
private def safe : Definition := ⟨"SAFE", ["X"], Level8.Ground.ifApplication truthTerm x (inc x)⟩
private def eager : Definition := ⟨"EAGER", ["X"], Level8.binary "ABSENT" missing (inc x)⟩

private def nestedWorld : World := { world with urwn := 1, depth := 2, defs := [bad, safe, eager] }

private def nestedCtx : Context :=
  { ctx with
    arities := ctx.arities ++ [("BAD", 1), ("SAFE", 1), ("EAGER", 1), ("ABSENT", 2), ("MISSING", 0)]
    axioms := ctx.axioms ++ [literal truthTerm] ++ nestedWorld.defs.map Definition.equation }

private def badTerm := unary "BAD" (.quote (.nat top))
private def safeTerm := unary "SAFE" (.quote (.nat top))
private def eagerTerm := unary "EAGER" (.quote (.nat top))
private def lambdaTerm : Term := .lambda ["X"] (inc x) (.cons (.quote (.nat top)) .nil)
private def live := Level9.Mixed.worldContext nestedCtx [nestedWorld] 1
private def nestedCtrl := Control.fromWorld live nestedWorld "DEFAULT"

private def input9 (term result : Term) (selected : World) : Level9.Mixed.Appeal :=
  ⟨"LEVEL9.PROOFP", literal term, [], some ⟨[], [selected],
    .node Level9.Wrapper.localMethod (literal term)
      [.node .axiom (literal result) [] (.inherited inherited8)]
      (.urewrite ⟨[term], [result], "DEFAULT", 1⟩)⟩⟩

#guard worldsOk nestedCtx [nestedWorld]
#guard Level9.Mixed.proofp nestedCtx (input9 safeTerm truthTerm nestedWorld)
#guard proofp nestedCtx (input safeTerm [] [] nestedWorld)
#guard
  (Live.build live [nestedWorld] 1 (plan safeTerm []) (literal safeTerm) []).any
    (fun witness => witness.claim == literal safeTerm && witness.checkTree nestedCtx)
#guard
  ((Level9.Live.compute live [nestedWorld] 1 "DEFAULT" [safeTerm]).bind fun computation =>
    computation.build live [truthTerm] (.node .axiom (literal truthTerm) [] .none)).any
      (fun witness => witness.claim == literal safeTerm && witness.checkTree nestedCtx)

-- The old unchanged residual is otherwise a valid inherited axiom.
#guard (Level9.Live.compute live [nestedWorld] 1 "DEFAULT" [badTerm]).isNone
#guard (Live.compute live [nestedWorld] 1 (plan badTerm [badTerm])).isNone
#guard !(proofp { nestedCtx with axioms := literal badTerm :: nestedCtx.axioms }
  (input badTerm [badTerm] [leaf (literal badTerm)] nestedWorld))
#guard !(Level9.Mixed.proofp { nestedCtx with axioms := literal badTerm :: nestedCtx.axioms }
  (input9 badTerm badTerm nestedWorld))

-- Argument evaluation reaches the sum after MISSING misses and before ABSENT
-- can fail operator lookup. One below the bound this is an ordinary miss.
#guard (ClauseRewrite.Live.tryGround nestedCtrl ⟨[], []⟩ eagerTerm true).isNone
#guard (ClauseRewrite.Live.tryGround nestedCtrl ⟨[], []⟩
  (unary "EAGER" (.quote (.nat (top - 1)))) true).any Option.isNone
#guard (ClauseRewrite.Live.tryGround nestedCtrl ⟨[], []⟩ lambdaTerm true).isNone

-- The source logical body returns the sum after the hard-error form.
example : Level8.Ground.resultTerm true (.nat (top + 1)) = truthTerm := by decide +kernel

#print axioms directFast
#print axioms formerlyAcceptedRejected
#print axioms ClauseRewrite.Live.tryGround_quoted_add
#print axioms ClauseRewrite.Live.GroundRuntime.attempt_of_run
#print axioms ClauseRewrite.Live.GroundRuntime.attempt_join

end Silmaril.Milawa.Level10.Live.GroundBoundaryTests
