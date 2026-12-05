module

import Silmaril.Logic.Milawa.Level11.Wrapper.Thms
meta import Silmaril.Logic.Milawa.Level11.Wrapper.Thms

namespace Silmaril.Milawa.Level11.Wrapper.Tests

private def x : Term := .var "X"
private def generalizedTerm : Term := .var "V"
private def originalTerm : Term := unary "F" x
private def kept : Term := .call "KEPT" .nil

private def extras : Induct.Extras :=
  ⟨generalizedTerm, [unary "Q" generalizedTerm], [[[("V", .quote (.nat 0))]]]⟩

private def old : Skeleton := .original [[originalTerm], [kept]]
private def generalized : Skeleton :=
  .step [[generalizedTerm], [kept]] (.generalizeFirst originalTerm "V") old
private def currentGoals : Goals :=
  Induct.childGoals (literal generalizedTerm) extras ++ [[kept]]
private def inducted : Skeleton := .step currentGoals (.induct extras) generalized
private def current : Skeleton := .step currentGoals (.world .simpleChangeWorld) inducted

private def childClaims : List Formula := (goalFormulas currentGoals).getD []
private def definitionF : Definition := ⟨"F", ["X"], x⟩
private def wrapperAxioms : List Formula :=
  Induct.sourceAxioms ++ Fertilize.sourceAxioms ++ ConditionalEqsubst.sourceAxioms ++ Elim.sourceAxioms
private def wrapperTheorems : List Formula :=
  Induct.sourceTheorems ++ Fertilize.sourceTheorems ++ ConditionalEqsubst.sourceTheorems ++ Elim.sourceTheorems
private def ctx : Context where
  arities := fixedArities ++ [("F", 1), ("Q", 1), ("KEPT", 0)]
  definitions := [definitionF]
  axioms := wrapperAxioms ++ [definitionF.equation] ++ childClaims
  theorems := wrapperTheorems

private def input : Wrapper.Input where
  claim := literal originalTerm
  core := ⟨[], "TACTIC.COMPILE-SKELETON", current, literal originalTerm,
    childClaims.map (fun f => .node .axiom f [] .none)⟩

example : input.sourceOk ctx = true := by decide
example : Induct.builderOk ctx = false := by decide
example : Induct.FormulaAxioms.truthNotNil ∉ ctx.axioms := by decide
example : Induct.FormulaAxioms.equality (.var "X1") (.var "Y1") (.var "X2") (.var "Y2")
    ∉ ctx.axioms := by decide

#guard match compile ctx input with
  | some (root@(.node .instantiation claim [.node .induction inductionClaim ps _] _)) =>
      claim == input.claim && inductionClaim == literal generalizedTerm &&
        ps.map Level1.Appeal.claim == Induct.premises inductionClaim extras &&
        root.checkTree ctx
  | _ => false

#guard (compile ctx { input with claim := literal kept }).isNone
#guard (compile ctx { input with core := { input.core with children := input.core.children.reverse } }).isNone

private def missingTheorem : Context :=
  { ctx with theorems := ctx.theorems.filter (· != Induct.SourceTheorems.ifWhenSame x (.var "Y") (.var "Z")) }
example : input.core.sourceOk missingTheorem = true := by decide
example : input.sourceOk missingTheorem = false := by decide
#guard (compile missingTheorem input).isNone

private def badArity : Context := { ctx with arities := ("CONS", 0) :: ctx.arities }
example : input.core.sourceOk badArity = true := by decide
example : input.sourceOk badArity = false := by decide

private def missingEquation : Context := { ctx with axioms := wrapperAxioms ++ childClaims }
example : input.core.sourceOk missingEquation = true := by decide
example : input.sourceOk missingEquation = false := by decide

private def unboundDefinition : Context :=
  let d : Definition := ⟨"F", ["X"], .var "Y"⟩
  { ctx with definitions := [d], axioms := d.equation :: ctx.axioms }
example : input.sourceOk unboundDefinition = false := by decide

-- An INDUCT appeal feeds FERTILIZE during the backward walk. Duplicate tail
-- conclusions have different appeal methods so changing their positions is visible.
private def y : Term := .var "Y"
private def fertilizeExtras : Fertilize.Extras := ⟨x, y⟩
private def mixedOld : Goals :=
  [[unary "F" x, Fertilize.negativeEquality y x], [kept], [kept]]
private def fertilizedGoals : Goals :=
  [[unary "F" y, Fertilize.negativeEquality y y], [kept], [kept]]
private def mixedExtras : Induct.Extras :=
  ⟨y, [unary "Q" y], [[[("Y", .quote (.nat 0))]]]⟩
private def mixedHead : Formula :=
  .por (literal (unary "F" y)) (literal (Fertilize.negativeEquality y y))
private def mixedGoal : Formula :=
  .por (literal (unary "F" x)) (literal (Fertilize.negativeEquality y x))
private def mixedCurrent : Goals := Induct.childGoals mixedHead mixedExtras ++ [[kept], [kept]]
private def mixedSkeleton : Skeleton :=
  .step mixedCurrent (.induct mixedExtras)
    (.step fertilizedGoals (.fertilize fertilizeExtras) (.original mixedOld))

private def mixedClaims : List Formula :=
  ((goalFormulas mixedCurrent).getD []).take (Induct.premises mixedHead mixedExtras).length
private def mixedCtx : Context :=
  { ctx with
    axioms := wrapperAxioms ++ [definitionF.equation, literal kept] ++ mixedClaims,
    theorems := ctx.theorems ++ [literal kept] }
private def mixedChildren : List Level1.Appeal :=
  mixedClaims.map (fun f => .node .axiom f [] .none) ++
    [.node .theorem (literal kept) [] .none, .node .axiom (literal kept) [] .none]
private def mixedInput : Wrapper.Input :=
  ⟨mixedGoal, ⟨[], "TACTIC.COMPILE-SKELETON", mixedSkeleton, mixedGoal, mixedChildren⟩⟩

example : mixedInput.sourceOk mixedCtx = true := by decide
example : mixedHead ∉ mixedCtx.axioms ∧ mixedHead ∉ mixedCtx.theorems := by decide
example : mixedGoal ∉ mixedCtx.axioms ∧ mixedGoal ∉ mixedCtx.theorems := by decide

#guard (compile mixedCtx mixedInput).any (fun proof =>
  proof.claim == mixedGoal && proof.checkTree mixedCtx)

#guard Id.run do
  let env := some (environment (ctx := mixedCtx) (worlds := []) (by decide))
  match Tactic.compileStep mixedCtx env (.induct mixedExtras) fertilizedGoals mixedCurrent mixedChildren with
  | none => return false
  | some child =>
    match Tactic.compileStep mixedCtx env (.fertilize fertilizeExtras) mixedOld fertilizedGoals child with
    | some (root :: .node .theorem first [] .none :: .node .axiom second [] .none :: []) =>
      return root.claim == mixedGoal && first == literal kept && second == literal kept &&
        root.checkTree mixedCtx
    | _ => return false

private def missingFertilizeTheorem : Context :=
  { mixedCtx with theorems := Induct.sourceTheorems ++ Fertilize.sourceTheorems.drop 1 ++
      ConditionalEqsubst.sourceTheorems ++ Elim.sourceTheorems ++ [literal kept] }
example : mixedInput.core.sourceOk missingFertilizeTheorem = true := by decide
example : Induct.sourceObligationsOk missingFertilizeTheorem = true := by decide
example : mixedInput.sourceOk missingFertilizeTheorem = false := by decide
#guard (compile missingFertilizeTheorem mixedInput).isNone

-- Both exported tags participate in one backward history.
private def hyp : Term := .var "H"
private def firstSubst : ConditionalEqsubst.Extras := ⟨hyp, x, y⟩
private def allSubst : ConditionalEqsubst.Extras := ⟨hyp, y, .var "Z"⟩
private def substOld : Goals := [[originalTerm], [kept]]
private def substFirst : Goals :=
  [[unary "NOT" hyp, ConditionalEqsubst.equalTerm x y], [hyp, originalTerm], [unary "F" y], [kept]]
private def substCurrent : Goals :=
  (ConditionalEqsubst.nextGoals .all allSubst substFirst).getD []
private def substHistory : Skeleton :=
  .step substCurrent (.conditionalEqsubst .all allSubst)
    (.step substFirst (.conditionalEqsubst .first firstSubst) (.original substOld))
private def substClaims : List Formula := (goalFormulas substCurrent).getD []
private def substCtx : Context := { ctx with axioms := ctx.axioms ++ substClaims }
private def substInput : Wrapper.Input :=
  ⟨literal originalTerm, ⟨[], "TACTIC.COMPILE-SKELETON", substHistory, literal originalTerm,
    substClaims.map (fun f => .node .axiom f [] .none)⟩⟩

example : substInput.sourceOk substCtx = true := by decide
example : literal originalTerm ∉ substCtx.axioms ∧ literal originalTerm ∉ substCtx.theorems := by decide
#guard (compile substCtx substInput).any (fun proof =>
  proof.claim == literal originalTerm && proof.checkTree substCtx)

private def missingConditionalTheorem : Context :=
  let missing := ConditionalEqsubst.equalNilOrTrue (.var "X") (.var "Y")
  { substCtx with theorems := substCtx.theorems.filter (· != missing) }
example : substInput.core.sourceOk missingConditionalTheorem = true := by decide
example : Induct.sourceObligationsOk missingConditionalTheorem = true := by decide
example : Fertilize.sourceObligationsOk missingConditionalTheorem = true := by decide
#guard (compile missingConditionalTheorem substInput).isNone

-- Both conditional substitutions feed the same history that reconstructs
-- an INDUCT node and then reverses FERTILIZE.
private def combinedFirst : Goals :=
  (ConditionalEqsubst.nextGoals .first firstSubst mixedCurrent).getD []
private def afterAll : Goals :=
  (ConditionalEqsubst.nextGoals .all allSubst combinedFirst).getD []
private def used : Level1.Appeal := .node .theorem (literal kept) [] .none
private def combinedGoals : Goals := (useGoals used.claim afterAll).getD []
private def combinedHistory : Skeleton :=
  .step combinedGoals (.world .simpleChangeWorld)
    (.step combinedGoals (.use used)
      (.step afterAll (.conditionalEqsubst .all allSubst)
        (.step combinedFirst (.conditionalEqsubst .first firstSubst) mixedSkeleton)))

private def combinedClaims : List Formula := (goalFormulas combinedGoals).getD []
private def combinedCtx : Context :=
  { mixedCtx with axioms := mixedCtx.axioms ++ combinedClaims }
private def combinedInput : Wrapper.Input :=
  ⟨mixedGoal, ⟨[], "TACTIC.COMPILE-SKELETON", combinedHistory, mixedGoal,
    combinedClaims.map (fun f => .node .axiom f [] .none)⟩⟩

example : combinedInput.historyCheck combinedCtx = true := by decide

example : ∃ proof, compile combinedCtx combinedInput = some proof ∧
    Level1.level.Accepts combinedCtx proof combinedInput.claim :=
  compile_complete (by decide)

#guard Id.run do
  let env := some (environment (ctx := combinedCtx) (worlds := []) (by decide))
  let some original := combinedHistory.compileHistory combinedCtx env combinedInput.core.children
    | return false
  return matchesGoals mixedOld original && Level1.Appeal.checkForest combinedCtx original

private def reversedInput : Wrapper.Input :=
  { combinedInput with core := { combinedInput.core with
      children := combinedInput.core.children.reverse } }
example : reversedInput.historyCheck combinedCtx = false := by decide

private def uncheckedInput : Wrapper.Input :=
  { combinedInput with core := { combinedInput.core with
      children := combinedInput.core.children.map (fun p => .node .theorem p.claim [] .none) } }
example : uncheckedInput.sourceOk combinedCtx = true := by decide
example : uncheckedInput.historyCheck combinedCtx = false := by decide

-- A cleanup that closes a goal needs the ambient discharge entries even
-- though the local source guard has already accepted the empty residual.
private def closedCleanup : Wrapper.Input :=
  let claim := literal trueTerm
  ⟨claim, ⟨[], "TACTIC.COMPILE-SKELETON",
    .step [] .cleanup (.original [[trueTerm]]), claim, []⟩⟩
private def cleanupCtx : Context :=
  { ctx with
    axioms := ctx.axioms ++ (Bridge.cleanupSources.filter (fun s => s.method == .axiom)).map
      Bridge.Source.formula
    theorems := ctx.theorems ++ (Bridge.cleanupSources.filter (fun s => s.method == .theorem)).map
      Bridge.Source.formula }
example : closedCleanup.sourceOk ctx = true := by decide
example : closedCleanup.historyCheck ctx = false := by decide
example : closedCleanup.historyCheck cleanupCtx = true := by decide
#guard (compile cleanupCtx closedCleanup).any (fun proof => proof.checkTree cleanupCtx)

private def subsumedCleanup : Wrapper.Input :=
  let claim := Formula.por (literal kept) (literal kept)
  ⟨claim, ⟨[], "TACTIC.COMPILE-SKELETON",
    .step [[kept]] .cleanup (.original [[kept, kept]]), claim,
    [.node .theorem (literal kept) [] .none]⟩⟩
example : Bridge.cleanupEnvOk mixedCtx = false := by decide
example : subsumedCleanup.historyCheck mixedCtx = true := by decide
#guard (compile mixedCtx subsumedCleanup).any (fun proof => proof.checkTree mixedCtx)

#print axioms Skeleton.compileHistory_complete
#print axioms Level11.compileCore_complete
#print axioms Input.historyCheck
#print axioms compile_complete

-- FIRST expands the first clause, then ALL expands only the remaining old tail.
private def carX := unary "CAR" x
private def cdrY := unary "CDR" y
private def elimFirstNames : Elim.Names := [("X", ["A", "D"])]
private def elimAllNames : Elim.Names := [("Y", ["B", "E"])]
private def elimFirstBlock : Goals :=
  [[unary "CONSP" x, carX], [unary "CAR" (Elim.consTerm (.var "A") (.var "D"))]]
private def elimAllBlock : Goals :=
  [[unary "CONSP" y, cdrY], [unary "CDR" (Elim.consTerm (.var "B") (.var "E"))]]
private def elimOld : Goals := [[carX], [cdrY]]
private def elimFirst : Goals := elimFirstBlock ++ [[cdrY]]
private def elimCurrent : Goals := elimFirstBlock ++ elimAllBlock
private def elimHistory : Skeleton :=
  .step elimCurrent (.elim .all elimAllNames)
    (.step elimFirst (.elim .first elimFirstNames) (.original elimOld))
private def elimClaims := (goalFormulas elimCurrent).getD []
private def elimCtx : Context := { ctx with axioms := ctx.axioms ++ elimClaims }
private def elimInput : Wrapper.Input :=
  ⟨literal carX, ⟨[], "TACTIC.COMPILE-SKELETON", elimHistory, literal carX,
    elimClaims.map (fun f => .node .axiom f [] .none)⟩⟩

example : elimInput.sourceOk elimCtx = true := by decide
example : literal carX ∉ elimCtx.axioms ∧ literal carX ∉ elimCtx.theorems := by decide
example : literal cdrY ∉ elimCtx.axioms ∧ literal cdrY ∉ elimCtx.theorems := by decide
#guard (compile elimCtx elimInput).any (fun proof =>
  proof.claim == literal carX && proof.checkTree elimCtx)
private def elimTailInput : Wrapper.Input :=
  { claim := literal cdrY
    core := { elimInput.core with claim := literal cdrY } }

#guard (compile elimCtx elimTailInput).any (fun proof =>
  proof.claim == literal cdrY && proof.checkTree elimCtx)

private def missingDestructor : Context :=
  { elimCtx with axioms := elimCtx.axioms.filter (· != Elim.consOfCarAndCdr) }
example : elimInput.core.sourceOk missingDestructor = true := by decide
example : elimInput.sourceOk missingDestructor = false := by decide
#guard (compile missingDestructor elimInput).isNone

private def missingElimTheorem : Context :=
  { elimCtx with theorems := elimCtx.theorems.filter (· != Elim.equalSymmetry) }
example : elimInput.core.sourceOk missingElimTheorem = true := by decide
example : elimInput.sourceOk missingElimTheorem = false := by decide
#guard (compile missingElimTheorem elimInput).isNone

#print axioms Induct.sourceObligations_iff
#print axioms Induct.sourceEnvironment
#print axioms Induct.compileStepWith_complete
#print axioms Induct.compileStepWith_checked
#print axioms Induct.compileStepWith_induction
#print axioms staticOk_iff
#print axioms environment
#print axioms fertilize_complete
#print axioms conditionalEqsubst_complete
#print axioms elim_complete
#print axioms Input.sourceOk
#print axioms Level11.compileCore_checked
#print axioms compile
#print axioms compile_checked
#print axioms compile_derives

end Silmaril.Milawa.Level11.Wrapper.Tests
