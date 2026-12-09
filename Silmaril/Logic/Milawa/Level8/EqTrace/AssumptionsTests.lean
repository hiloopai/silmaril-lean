module

import Silmaril.Logic.Milawa.Level8.Thms
import Silmaril.Logic.Milawa.Level8.EqTrace.Thms
import all Silmaril.Logic.Milawa.Level8.Inference.Defs
import all Silmaril.Logic.Milawa.Level8.TraceStep.Defs
import all Silmaril.Logic.Milawa.Level8.Witness.Defs

namespace Silmaril.Milawa.Level8

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"

private def facts : Context where
  arities := [("EQUAL", 2), ("IFF", 2), ("IF", 3), ("NOT", 1)]
  axioms := [EqTrace.pequalReflexivity]
  theorems := [EqTrace.notWhenNil, EqTrace.notTruthOrNotNil, EqTrace.pequalTransitivity,
    EqTrace.relationNilOrTruth true, EqTrace.relationNilOrTruth false,
    EqTrace.relationSymmetry true, EqTrace.relationSymmetry false, relationTransitivity true]

private def nhyp (mode : Bool) (x y : Term) : Term :=
  notTerm (binary (EqTrace.relationName mode) x y)

private def ab : EqTrace.Tree := .node .directIff ⟨a, b, true⟩ []
private def bc : EqTrace.Tree := .node .directIff ⟨b, c, true⟩ []
private def box : Hypbox := ⟨[b, nhyp true a b], [nhyp true b c, a]⟩
private def forward : EqTrace.Tree := .node .trans1 ⟨a, c, true⟩ [ab, bc]
private def assumptions : Trace := .assumptions ⟨box, c, a, true⟩ forward
private def equalAssumptions : Trace :=
  .assumptions ⟨⟨[nhyp false a b], []⟩, b, a, false⟩ (.node .primary ⟨a, b, false⟩ [])

private def input (trace : Trace) (goals : List Formula := []) : RuleAppeal :=
  ⟨"RW.COMPILE-TRACE", trace.formula, goals.map (fun f => .node .theorem f [] .none),
    .compileTrace trace⟩

example : ruleLevel.check facts (input assumptions) =
    some (under box.formula (relation true c a)) := by decide

example : ruleLevel.check facts (input equalAssumptions) = some equalAssumptions.formula :=
  by decide

example : assumptions.forced = [] := rfl

example : (Trace.assumptions ⟨box, a, c, true⟩ forward).guard facts = false := by decide

example : (Trace.assumptions ⟨box, c, a, false⟩ forward).guard facts = false := by decide

example : (Trace.assumptions ⟨⟨[nhyp true a b], []⟩, c, a, true⟩ forward).guard facts =
    false := by decide

example : (Trace.assumptions ⟨box, c, a, true⟩ (.node .trans1 ⟨a, c, true⟩ [bc, ab])).guard facts =
    false := by decide

private def firstForce : Trace := .leaf ⟨box, a, truthTerm, true⟩ .force
private def secondForce : Trace := .leaf ⟨box, truthTerm, truthTerm, true⟩ .force

private def composed : Trace :=
  .transitivity ⟨box, c, truthTerm, true⟩
    (.transitivity ⟨box, c, truthTerm, true⟩ assumptions firstForce) secondForce

private def ordered : List Formula := [firstForce.formula, secondForce.formula]

private def withForces : Context := { facts with theorems := ordered ++ facts.theorems }

example : composed.forced = ordered := rfl

example : ruleLevel.check withForces (input composed ordered) = some composed.formula := by decide

example : (input composed ordered.reverse).sourceGuard withForces = false := by decide

example : (input composed (assumptions.formula :: ordered)).sourceGuard withForces = false :=
  by decide

private def noSymmetry : Context :=
  { facts with theorems := facts.theorems.filter (· != EqTrace.relationSymmetry true) }

example : (input assumptions).sourceGuard noSymmetry = true := by decide
example : ((input assumptions).lower noSymmetry).isNone = true := by decide

private def liveCtx : Context :=
  { facts with axioms := Level6.Source.axiomGates, theorems := Level6.Source.theoremGates }

private theorem live : Level6.SourceContext liveCtx :=
  ⟨fun _ h => h, fun _ h => h, ⟨rfl, rfl, rfl, rfl⟩⟩

-- The selected recipe spans both clauses and reverses a composed IFF.
example : ∃ recipe, assumptionsRecipe ⟨box, c, a, true⟩ forward = some recipe ∧
    recipe.inputsOk liveCtx = true := by
  have guard : assumptions.guard liveCtx = true := by decide
  obtain ⟨recipe, built⟩ := assumptions_recipe_of_guard guard
  exact ⟨recipe, built, assumptions_facts_of_guard live guard recipe built⟩

#print axioms assumptions_facts_of_guard
#print axioms EqTrace.compile_tree_inputs
#print axioms EqTrace.Recipe.inputsOk_cast
#print axioms EqTrace.swap_relation_inputs
#print axioms assumptions_recipe_of_guard
#print axioms Trace.compile_accepted
#print axioms compile_trace_lower

end Silmaril.Milawa.Level8
