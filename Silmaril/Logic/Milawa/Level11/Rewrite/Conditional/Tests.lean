module

import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.Thms
meta import Silmaril.Logic.Milawa.Level11.Rewrite.Conditional.Defs

namespace Silmaril.Milawa.Level11.Rewrite.Conditional.Tests

open ClauseRewrite.Live (application failTrace forceTrace StepRecord)
open Level1 (Appeal)

private def a : Term := .var "A"
private def x : Term := .var "X"
private def z : Term := .var "Z"
private def target : Term := unary "F" a
private def rule : Rule :=
  ⟨"CONDITIONAL", "OUTSIDE", [⟨x, .weak, false, 0⟩], "IFF", unary "F" x, x, [], []⟩

private def liveWorld : World :=
  { index := 4, forcingp := true, blimit := 1
    theories := [("LIVE", .node "F" .empty .empty [("OUTSIDE", [rule])]), ("LIVE", .empty)] }

private def worlds : List World := [liveWorld, { liveWorld with theories := [] }]
private def forceAt (last : Term) : Formula := (forceTrace ⟨[last], []⟩ a).formula

private def rewriteStep (last : Term) : Level8.CcStep :=
  let box : Level8.Hypbox := ⟨[last], []⟩
  ⟨target, box, .rewrite (.conditionalRule (application box target true rule [("X", a)])
    [forceTrace box a])⟩

private def lastStep (last : Term) : Level8.CcStep :=
  let box : Level8.Hypbox := ⟨[], [a]⟩
  ⟨last, box, .rewrite (failTrace box last true)⟩

private def openPlan : Plan :=
  .live ⟨⟨[target, z], [z, a], "LIVE", [forceAt z]⟩,
    [lastStep z, rewriteStep z].mapM StepRecord.ofStep⟩

private def closedPlan : Plan :=
  .live ⟨⟨[target, trueTerm], [], "LIVE", [forceAt trueTerm]⟩, none⟩

private def wrongRecord : Plan :=
  .live ⟨⟨[target, z], [z, a], "LIVE", [forceAt z]⟩,
    [rewriteStep z, lastStep z].mapM StepRecord.ofStep⟩

private def plans : List Plan := [openPlan, .failed [z], closedPlan, openPlan]
private def views : List PlanView := plans.map Plan.view
private def allGoals : Goals := [[z, a], [z], [z, a]] ++ forcedClauses [forceAt trueTerm, forceAt z]
private def tail : Goals := [forcedClause (forceAt z), [z]]
private def firstGoals : Goals := [[z, a]] ++ tail ++ forcedClauses [forceAt z]

private def claimOf (clause : Clause) : Formula :=
  (clauseFormula clause).getD (literal nilTerm)

private def ctx : Context where
  arities := [("F", 1), ("IFF", 2), ("EQUAL", 2), ("IF", 3), ("NOT", 1)]
  axioms := [literal trueTerm] ++ (allGoals.map claimOf) ++
    (Bridge.formulaSources.filter (fun s => s.method == .axiom)).map Bridge.Source.formula
  theorems := [rule.formula, Level8.RuleTrace.hypothesisSchema, Level8.RuleTrace.truthCases true,
    Level8.relationReflexivity true, Level8.relationTransitivity true, Level8.iffTWhenNotNil,
    Level8.iffTWhenNil, Level8.transitivityOfIff, Level8.Inference.notTOrNotNil,
    claimOf (forcedClause (forceAt z)), literal z] ++
      (Bridge.formulaSources.filter (fun s => s.method == .theorem)).map Bridge.Source.formula

private def ax (f : Formula) : Appeal := .node .axiom f [] .none
private def thm (f : Formula) : Appeal := .node .theorem f [] .none

#guard match forceAt z with | .por .. => true | _ => false
#guard Bridge.formulaEnvOk ctx
#guard sourceFirst ctx worlds 4 openPlan ([target, z] :: tail) firstGoals
#guard !(sourceFirst ctx worlds 4 wrongRecord ([target, z] :: tail) firstGoals)
#guard !(sourceFirst ctx worlds.reverse 4 openPlan ([target, z] :: tail) firstGoals)
#guard sourceAll ctx worlds 4 plans (views.map PlanView.original) allGoals
#guard !(sourceAll ctx worlds 4 plans (views.map PlanView.original)
  ([[z, a], [z], [z, a]] ++ forcedClauses [forceAt z, forceAt trueTerm]))

private def methods (proofs : List Appeal) : List Level1.Method :=
  proofs.map fun (.node method _ _ _) => method

private def firstBuilt : Option (List Level1.Method) := do
  let input ← GoalVector.check ctx
    (openPlan.view.prime.toList ++ (tail ++ forcedClauses openPlan.view.forced))
    [ax (claimOf [z, a]), thm (claimOf (forcedClause (forceAt z))), thm (literal z),
      ax (claimOf (forcedClause (forceAt z)))]
  let output ← buildFirst worlds 4 openPlan tail input
  return methods (output.proofs.drop 1)

#guard firstBuilt == some [.theorem, .theorem]

private def allBuilt : Option (List Formula × List Level1.Method) := do
  let input ← GoalVector.check ctx
    (residuals views ++ forcedClauses (forcedAll views))
    [ax (claimOf [z, a]), thm (literal z), ax (claimOf [z, a]),
      ax (claimOf (forcedClause (forceAt trueTerm))), ax (claimOf (forcedClause (forceAt z)))]
  let output ← buildAll worlds 4 plans input
  return (output.proofs.map Appeal.claim, methods ((output.proofs.drop 1).take 1))

#guard allBuilt == some ([claimOf [target, z], literal z, claimOf [target, trueTerm],
  claimOf [target, z]], [.theorem])

private def tuple (xs : List Object) : Object := xs.foldr .cons .nil
private def variablesOnly : Decoders where
  term := fun o => match o with
    | .symbol name => if variableName name then some (.var name) else none
    | _ => none
  formula := fun _ => none
  step := fun _ => none

private def rawFast : Object :=
  tuple [.symbol "FAST", tuple [.symbol "X"], tuple [.symbol "A"], .symbol "LIVE", .nil, .nil]
#guard ((decodeFirst variablesOnly ctx worlds (tuple [.nat 4, rawFast])).map
  (fun request => request.records.view.prime)) == some (some [a])
#guard (decodeFirst variablesOnly ctx worlds (tuple [.nat 5, rawFast])).isNone
#guard (decodePlan variablesOnly
  (tuple [.symbol "SLOW", tuple [.symbol "X"], .nil, .symbol "LIVE", .nil, .nil])).isNone

#print axioms Plan.build_complete
#print axioms buildFirst_complete
#print axioms buildAll_complete
#print axioms first_witness
#print axioms all_witness

end Silmaril.Milawa.Level11.Rewrite.Conditional.Tests
