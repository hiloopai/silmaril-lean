module

import Silmaril.Logic.Milawa.Level11.Thms
import Silmaril.Logic.Milawa.Level11.Extras.Defs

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
  let seed := { ctx with axioms := [premise] }
  let some [witness] := compileCleanupSubsumed seed [targetClause] [sourceClause] [ax premise] |
    return false
  return Level1.level.check seed witness == some goal

example : weakeningChecks = true := by decide

private def obviousCleanup : Input :=
  { input with
    skeleton := .step [] .cleanup (.original [[truth]])
    children := []
    claim := literal truth }

example : obviousCleanup.sourceOk ctx = true := by decide
example : level.check ctx obviousCleanup = none := by decide

private def withBridges (seed : Context) (sources : List Bridge.Source) : Context :=
  { seed with
    axioms := seed.axioms ++ (sources.filter (fun s => s.method == .axiom)).map Bridge.Source.formula
    theorems := seed.theorems ++
      (sources.filter (fun s => s.method == .theorem)).map Bridge.Source.formula }

private def not (term : Term) : Term := unary "NOT" term

private def cleanupOriginal : Goals :=
  [[truth], [.quote (.nat 3)], [not nilTerm], [call2 "IFF" nilTerm nilTerm],
    [x, not x], [v, not x, x],
    [call2 "EQUAL" nilTerm (not y), nilTerm, v],
    [ifTerm (call2 "IFF" w nilTerm) nilTerm truth, v],
    [call2 "EQUAL" (not y) nilTerm, v]]

private def cleanupCurrent : Goals := [[w, v], [y, v]]
private def cleanupClaim : Formula :=
  .por (literal (call2 "EQUAL" nilTerm (not y))) (.por (literal nilTerm) (literal v))

private def cleanupCtx : Context :=
  withBridges { ctx with axioms := ctx.axioms ++
    [.por (literal w) (literal v), .por (literal y) (literal v)] } Bridge.cleanupSources

private def fullCleanup : Input :=
  { input with
    skeleton := .step cleanupCurrent .cleanup (.original cleanupOriginal)
    claim := cleanupClaim
    children := [ax (.por (literal w) (literal v)), ax (.por (literal y) (literal v))] }

example : cleanupGoals cleanupOriginal = some cleanupCurrent := by decide
example : Bridge.cleanupEnvOk cleanupCtx = true := by decide
example : fullCleanup.sourceOk cleanupCtx = true := by decide
example : level.check cleanupCtx fullCleanup = some cleanupClaim := by decide
private def complementaryClaim : Formula := .por (literal v) (.por (literal (not x)) (literal x))

example : level.check cleanupCtx { fullCleanup with claim := complementaryClaim } =
    some complementaryClaim := by decide
example : level.check cleanupCtx obviousCleanup = some (literal truth) := by decide

private def used : Formula := .pnot (.por (.pequal x y) (.pnot (.pequal v w)))
private def oldUse : Goals := [[x, y], [v]]
private def newUse : Goals := [[useLiteral used, x, y], [v]]
private def useClaim : Formula := .por (literal x) (literal y)
private def useChild : Formula := .por (literal (useLiteral used)) useClaim
private def useCtx : Context :=
  withBridges { ctx with axioms := ctx.axioms ++ [used, useChild, literal v] } Bridge.useSources
private def useInput : Input :=
  { input with
    skeleton := .step newUse (.use (ax used)) (.original oldUse)
    claim := useClaim
    children := [ax useChild, ax (literal v)] }

example : compileFormula used =
    ifTerm (ifTerm (call2 "EQUAL" x y) truth (ifTerm (call2 "EQUAL" v w) nilTerm truth))
      nilTerm truth := by decide
example : Bridge.useEnvOk useCtx = true := by decide
example : useInput.sourceOk useCtx = true := by decide
example : level.check useCtx useInput = some useClaim := by decide
example : level.check useCtx { useInput with claim := literal v } = some (literal v) := by decide
example : useSourceOk useCtx (ax used) oldUse [[v], [useLiteral used, x, y]] = false := by decide
example : useSourceOk useCtx (.node .theorem used [] .none) oldUse newUse = false := by decide
example : ({ useInput with worlds := [] } : Input).sourceOk
    { useCtx with theorems := [] } = true := by decide
example : level.check { useCtx with theorems := [] } { useInput with worlds := [] } = none :=
  by decide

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
example : ((World.find 7 [world, { world with depth := 10 }]).map World.depth) = some 8 := by decide
example : ((World.find 9 [world]).map World.depth) = none := by decide

example : Tactic.sourceStepOk ctx (.world .simpleChangeWorld) [[x], [y]] [[y], [x]] =
    false := by decide
example : Tactic.sourceStepOk ctx (.world (.updateNoexec ["QUOTE"] [])) [[x]] [[x]] =
    false := by decide
example : Tactic.sourceStepOk ctx (.world (.restrict "DEFAULT" "RULE" [.var "NIL"])) [[x]] [[x]] =
    false := by decide

private def objList (objects : List Object) : Object := objects.foldr Object.cons .nil
private def decodeVariable : Object → Option Term
  | .symbol name => some (.var name)
  | _ => none

private def worldTags : List (String × Object) :=
  [("SIMPLE-CHANGE-WORLD", .nat 31),
    ("E/D", objList [.symbol "T", .nat 19, .nat 31]),
    ("CREATE-THEORY", objList [.symbol "NIL", .symbol "T"]),
    ("RESTRICT", objList [.symbol "DEFAULT", .symbol "RULE", .cons (.symbol "X") (.nat 2)]),
    ("UPDATE-NOEXEC", objList [.cons (.symbol "F") (.nat 2), .nat 8]),
    ("CHEAPEN", objList [.symbol "DEFAULT", .nat 31])]

example : worldTags.all (fun (tag, extra) =>
    (WorldStep.projectExtras decodeVariable tag extra).any (fun step =>
      step.tag == tag && Tactic.sourceStepOk ctx (.world step) [[x], [y]] [[x], [y]])) =
    true := by decide
example : (WorldStep.projectExtras decodeVariable "E/D" (objList [.symbol "T", .nat 19])).isSome =
    false := by decide
example : (WorldStep.projectExtras decodeVariable "CREATE-THEORY"
    (.cons (.symbol "T") (.cons (.symbol "NIL") (.nat 9)))).isSome = false := by decide
example : (WorldStep.projectExtras decodeVariable "RESTRICT"
    (objList [.nat 7, .symbol "RULE", .nil])).isSome = false := by decide
example : (WorldStep.projectExtras decodeVariable "UPDATE-NOEXEC"
    (objList [objList [.symbol "QUOTE"], .nil])).isSome = false := by decide
example : (Tactic.projectGeneralizationExtras decodeVariable "GENERALIZE-FIRST"
    (.cons (.symbol "X") (.symbol "V"))).isSome = true := by decide
example : (Tactic.projectGeneralizationExtras decodeVariable "GENERALIZE-ALL"
    (objList [.symbol "X", .symbol "V"])).isSome = false := by decide
example : (Tactic.projectGeneralizationExtras decodeVariable "GENERALIZE-ALL"
    (.cons (.symbol "X") (.symbol "T"))).isSome = false := by decide

#print axioms generalizeFirst_guard_iff
#print axioms generalizeAll_guard_iff
#print axioms worldStep_guard_iff
#print axioms generalizeFirst_complete
#print axioms generalizeAll_complete
#print axioms worldStep_complete
#print axioms normalizeNots
#print axioms cleanupGoals
#print axioms sourceAccepts
#print axioms worldsOk
#print axioms compile
#print axioms level
#print axioms replace_undo
#print axioms generalizeClause_derives
#print axioms sourceAccepts_iff
#print axioms compileCleanup_complete
#print axioms compileUse_complete
#print axioms cleanup_cover
#print axioms Bridge.compileFormulaProofs
#print axioms World.find_ok
#print axioms compile_checked
#print axioms level_refines
#print axioms level_contract

end Silmaril.Milawa.Level11.Tests
