module

import Silmaril.Logic.Milawa.Level11.Thms

namespace Silmaril.Milawa.Level11.Tests

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def v : Term := .var "V"
private def w : Term := .var "W"
private def truth : Term := .quote .truth
private def nilTerm : Term := .quote .nil
private def f (arg : Term) : Term := unary "F" arg

private def defn : Definition := ⟨"F", ["X"], x⟩

private def rule : Rule where
  name := "RULE"
  kind := "REWRITE"
  hyps := [⟨f x, .weak, true, 1⟩]
  equiv := "IFF"
  lhs := f x
  rhs := x
  restrictions := [unary "SYNTAX-ONLY" x]
  criticalHyps := [f x]

private def theory : Theory := .node "F" .empty .empty [("REWRITE", [rule])]

private def world : World where
  index := 7
  forcingp := false
  betamode := "NIL"
  liftlimit := 1
  splitlimit := 2
  blimit := 3
  rlimit := 4
  rwn := 5
  urwn := 6
  noexec := ["F"]
  theories := [("DEFAULT", theory)]
  defs := [defn]
  depth := 8
  allrules := [rule]
  assmPrimaryp := true
  assmSecondaryp := false
  assmDirectp := true
  assmNegativep := false

private def currentClaim : Formula := .por (literal w) (literal v)
private def originalClaim : Formula := .por (literal x) (.por (literal y) (literal x))

private def ctx : Context where
  arities := [("F", 1), ("IFF", 2), ("NOT", 1), ("EQUAL", 2), ("IF", 3)]
  axioms := [defn.equation, currentClaim, literal (f v)]
  theorems := [rule.formula]

private def ax (claim : Formula) : Level1.Appeal := .node .axiom claim [] .none

private def original : Skeleton := .original [[x, y, x], [f x]]
private def cleaned : Skeleton := .step [[y, x], [f x]] .cleanup original
private def generalized : Skeleton := .step [[y, v], [f v]] (.generalizeAll x "V") cleaned
private def current : Skeleton := .step [[w, v], [f v]] (.generalizeFirst y "W") generalized

private def input : Input where
  worlds := [world]
  method := "TACTIC.COMPILE-SKELETON"
  skeleton := .step [[w, v], [f v]] (.world (.restrict "DEFAULT" "RULE" rule.restrictions)) current
  claim := originalClaim
  children := [ax currentClaim, ax (literal (f v))]

example : input.sourceOk ctx = true := by decide
example : level.Accepts ctx input originalClaim := by unfold Level.Accepts; decide
example : Level1.Derives ctx originalClaim :=
  level_contract (input := input) (by unfold Level.Accepts; decide)

example : level.Accepts ctx { input with claim := literal (f x) } (literal (f x)) := by
  unfold Level.Accepts
  decide

-- A checked goal vector keeps order and multiplicity.
example : ({ input with children := input.children.reverse } : Input).sourceOk ctx = false := by decide
example : ({ input with children := input.children ++ [ax currentClaim] } : Input).sourceOk ctx =
    false := by decide
example : ({ input with claim := currentClaim } : Input).sourceOk ctx = false := by decide
example : ({ input with method := "SKIP-FIRST" } : Input).sourceOk ctx = false := by decide
example : (Skeleton.original [[]]).sourceOk ctx = false := by decide

private def invalidChild : Input :=
  { input with children := [ax currentClaim, .node .theorem (literal (f v)) [] .none] }

example : invalidChild.sourceOk ctx = true := by decide
example : level.check ctx invalidChild = none := by decide

-- Generalize-first requires actual progress and checks freshness only in the first clause.
example : Tactic.sourceStepOk ctx (.generalizeFirst x "Y") [[x], [y]] [[y], [y]] = true := by decide
example : Tactic.sourceStepOk ctx (.generalizeAll x "Y") [[x], [y]] [[y], [y]] = false := by decide
example : Tactic.sourceStepOk ctx (.generalizeAll x "W") [[y]] [[y]] = true := by decide
example : Tactic.sourceStepOk ctx (.generalizeFirst x "W") [[y]] [[y]] = false := by decide
example : Tactic.sourceStepOk ctx (.generalizeAll (unary "UNKNOWN" x) "W") [[y]] [[y]] =
    false := by decide

private def lambdaGoal : Term := .lambda ["V"] v (.cons (f x) .nil)
private def lambdaGeneralized : Term := .lambda ["V"] v (.cons v .nil)

example : occursFree "V" lambdaGoal = false := by decide
example : replaceTerm (f x) v lambdaGoal = lambdaGeneralized := by decide
example : lambdaGeneralized.substitute [("V", f x)] = lambdaGoal := by
  exact replace_undo lambdaGoal (f x) "V" (by decide)

example : Level1.Derives { ctx with axioms := [literal lambdaGeneralized] } (literal lambdaGoal) :=
  generalizeClause_derives (head := lambdaGoal) (tail := []) (expr := f x) (name := "V")
    (by decide) (by decide) (by decide) (by decide)
    (Level1.level_contract (input := ax (literal lambdaGeneralized))
      (by unfold Level.Accepts; decide))

-- Cleanup retains the last occurrence of a literal and the last equal set of literals.
example : cleanupGoals [[x, y, x], [x, w], [w, x]] = some [[y, x], [w, x]] := by decide
example : cleanupGoals [[nilTerm], [x]] = none := by decide
example : cleanupGoals [[x, unary "NOT" x], [unary "NOT" nilTerm]] = some [] := by decide
example : cleanupGoals [[unary "NOT" (unary "NOT" x), nilTerm, y]] = some [[x, y]] := by decide

example : cleanupGoals [[.call "IF" (.cons (unary "NOT" x) (.cons nilTerm (.cons truth .nil))),
    .call "IFF" (.cons nilTerm (.cons y .nil))]] = some [[x, unary "NOT" y]] := by decide

private def sourceClause : Clause := [w, y, x]
private def targetClause : Clause := [x, y, x, v, w]
private def weakeningChecks : Bool := Id.run do
  let some premise := clauseFormula sourceClause | return false
  let some goal := clauseFormula targetClause | return false
  let some witness := weaken [(sourceClause, ax premise)] targetClause | return false
  return Level1.level.check { ctx with axioms := [premise] } witness == some goal

example : weakeningChecks = true := by decide

private def obviousCleanup : Input :=
  { input with
    skeleton := .step [] .cleanup (.original [[truth]])
    children := []
    claim := literal truth }

example : obviousCleanup.sourceOk ctx = true := by decide
example : level.check ctx obviousCleanup = none := by decide

-- Check all worlds and both rule stores. Syntax restrictions are syntax-only.
example : worldsOk ctx [world] = true := by decide
example : worldsOk { ctx with theorems := [] } [world] = false := by decide
example : worldsOk { ctx with axioms := [] } [world] = false := by decide
example : worldsOk { ctx with arities := [("F", 1), ("IFF", 1)] } [world] = false := by decide
example : worldsOk ctx [{ world with allrules := [{ rule with criticalHyps := rule.restrictions }] }] =
    false := by decide
example : worldsOk ctx [world, { world with noexec := ["NIL"] }] = false := by decide
example : worldsOk ctx [{ world with
    allrules := []
    theories := [("DEFAULT", .node "Y" .empty .empty [("REWRITE", [rule])])] }] = false := by decide
example : worldsOk ctx [{ world with
    allrules := []
    theories := []
    defs := [⟨"F", ["X"], y⟩] }] = false := by decide
example : ((findWorld 7 [world, { world with depth := 10 }]).map World.depth) = some 8 := by decide
example : ((findWorld 9 [world]).map World.depth) = none := by decide

example : Tactic.sourceStepOk ctx (.world .simpleChangeWorld) [[x], [y]] [[y], [x]] =
    false := by decide
example : Tactic.sourceStepOk ctx (.world (.updateNoexec ["QUOTE"] [])) [[x]] [[x]] =
    false := by decide
example : Tactic.sourceStepOk ctx (.world (.restrict "DEFAULT" "RULE" [.var "NIL"])) [[x]] [[x]] =
    false := by decide

#print axioms normalizeNots
#print axioms cleanupGoals
#print axioms sourceAccepts
#print axioms worldsOk
#print axioms compile
#print axioms level
#print axioms replace_undo
#print axioms generalizeClause_derives
#print axioms sourceAccepts_iff
#print axioms findWorld_ok
#print axioms compile_checked
#print axioms level_refines
#print axioms level_contract

end Silmaril.Milawa.Level11.Tests
