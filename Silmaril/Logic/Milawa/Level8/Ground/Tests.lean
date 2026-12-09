module

import Silmaril.Logic.Milawa.Level8.Ground.Thms
meta import Silmaril.Logic.Milawa.Defs
meta import Silmaril.Logic.Milawa.Level1.Defs
meta import Silmaril.Logic.Milawa.Level8.Defs
meta import Silmaril.Logic.Milawa.Level8.Inference.Defs
meta import Silmaril.Logic.Milawa.Level8.Ground.Evaluator.Defs
meta import Silmaril.Logic.Milawa.Level8.Ground.Defs
meta import Silmaril.Logic.Milawa.Level8.Ground.Thms

namespace Silmaril.Milawa.Level8.Ground

private def num (n : Nat) : Term := .quote (.nat n)

private def call (name : String) (args : List Term) : Term := .call name (.ofList args)

private def reversePair : Definition :=
  ⟨"PAIR", ["X", "Y"], call "CONS" [.var "Y", .var "X"]⟩

private def forwardPair : Definition :=
  ⟨"PAIR", ["X", "Y"], call "CONS" [.var "X", .var "Y"]⟩

private def countDown : Definition :=
  ⟨"DOWN", ["N"], ifTerm (call "<" [.var "N", num 1]) (num 9)
    (call "DOWN" [call "-" [.var "N", num 1]])⟩

private def nullary : Definition := ⟨"ZERO", [], num 0⟩

private def ctx : Context :=
  let definitions := [reversePair, forwardPair, countDown, nullary]
  { arities := initialArities ++ [("IFF", 2), ("PAIR", 2), ("DOWN", 1), ("ZERO", 0), ("STUCK", 0)]
    definitions
    axioms := [equalWhenSame, pequalReflexivity, ifWhenNil, ifWhenNonNil] ++
      definitions.map Definition.equation
    theorems := [iffFromPequal, Inference.notTOrNotNil, pequalCommutativity, transitivityOfPequal,
      iffTWhenNonNil, substituteIntoNotPequal] }

private def checks (context : Context) (step : Step) : Bool :=
  (level.check context step == some step.header.formula) &&
    match reduce context step with
    | some appeal => Level1.level.check context appeal == some step.header.formula
    | none => false

private def trace (lhs rhs : Term) (depth : Nat) (iffp : Bool := false)
    (box : Hypbox := ⟨[], []⟩) : Step :=
  ⟨⟨box, lhs, rhs, iffp⟩, depth⟩

-- Zero rejects even a quote. All structural recursion within a primitive
-- expression uses the same positive depth and keeps argument positions.
#guard eval ctx 0 (num 1) == none
#guard eval ctx 1 (num 1) == some (.nat 1)
private def arithmetic : Term := call "-" [call "+" [num 7, num 2], call "-" [num 5, num 2]]
#guard checks ctx (trace arithmetic (num 6) 1)
#guard recognizes ctx 1 arithmetic (num 6) false
#guard !recognizes ctx 1 arithmetic (num 6) true
#guard !(trace arithmetic (num 0) 1).sourceGuard ctx
#guard checks ctx (trace (call "CDR" [num 0]) nilTerm 1)

-- The first definition controls the result. Unfolding a definition body
-- consumes one depth unit, including nullary and recursive functions.
private def pair : Term := call "PAIR" [call "ZERO" [], num 2]
private def pairRhs : Term := .quote (.cons (.nat 2) (.nat 0))
#guard eval ctx 1 pair == none
#guard checks ctx (trace pair pairRhs 2)
#guard eval ctx 2 (call "PAIR" [call "ZERO" [], call "ZERO" []]) == some (.cons (.nat 0) (.nat 0))
#guard eval { ctx with definitions := [forwardPair, reversePair, countDown, nullary] } 2 pair ==
  some (.cons (.nat 0) (.nat 2))
#guard eval ctx 3 (call "DOWN" [num 2]) == none
#guard checks ctx (trace (call "DOWN" [num 2]) (num 9) 4)

-- Definitions are live axioms throughout the environment, not theorem-table
-- facts. Invalid definitions cannot be skipped, including after a good match.
private def deadDefinitionCtx : Context :=
  { ctx with axioms := ctx.axioms.filter (· != reversePair.equation)
             theorems := reversePair.equation :: ctx.theorems }
#guard eval deadDefinitionCtx 2 pair == none
#guard eval deadDefinitionCtx 1 (num 1) == none
#guard ((reduce ctx (trace pair pairRhs 2)).bind (Level1.level.check deadDefinitionCtx)).isNone
private def openDefinition : Definition := ⟨"ZERO", [], .var "FREE"⟩
#guard eval { ctx with definitions := [openDefinition], axioms := openDefinition.equation :: ctx.axioms }
  2 (call "ZERO" []) == none
private def duplicateFormals : Definition := ⟨"PAIR", ["X", "X"], .var "X"⟩
#guard eval { ctx with definitions := [duplicateFormals], axioms := duplicateFormals.equation :: ctx.axioms }
  2 pair == none

-- An unselected branch may fail to evaluate, but it still has valid syntax,
-- registered arities and no free variables.
private def stuck : Term := call "STUCK" []
#guard checks ctx (trace (ifTerm (num 0) (num 7) stuck) (num 7) 1)
#guard checks ctx (trace (ifTerm nilTerm stuck (num 8)) (num 8) 1)
#guard eval ctx 1 (ifTerm (num 0) stuck (num 7)) == none
#guard eval ctx 1 (ifTerm truthTerm (num 7) (.var "FREE")) == none
#guard eval ctx 1 (ifTerm truthTerm (num 7) (call "CAR" [])) == none
#guard eval ctx 1 (call "CONS" [num 1, stuck]) == none

-- Applied lambdas eagerly evaluate their actuals, then spend one unit on
-- the body. The nested lambda shadows X and keeps its own body closed.
private def lambdaPair : Term :=
  .lambda ["X", "Y"]
    (.lambda ["X", "Z"] (call "CONS" [.var "Z", .var "X"]) (.ofList [.var "Y", .var "X"]))
    (.ofList [call "+" [num 2, num 3], num 4])
#guard eval ctx 2 lambdaPair == none
#guard checks ctx (trace lambdaPair (.quote (.cons (.nat 5) (.nat 4))) 3)
#guard checks ctx (trace (.lambda [] (num 5) .nil) (num 5) 2)
#guard eval ctx 2 (.lambda [] (num 5) (.ofList [num 0])) == none
#guard eval ctx 4 (.lambda ["X"] (num 5) (.ofList [stuck])) == none

-- Primitives take precedence over definitions even when the base evaluation
-- fails. The first fixture exercises the pinned standalone addition bound.
private def shadowPlus : Definition := ⟨"+", ["X", "Y"], num 0⟩
#guard eval { ctx with definitions := [shadowPlus], axioms := shadowPlus.equation :: ctx.axioms }
  3 (call "+" [num 1073741823, num 1]) == none
#guard eval ctx 1 (call "+" [num 1073741822, num 1]) == some (.nat 1073741823)
#guard eval { ctx with arities := [("IF", 2)], definitions := [] } 3 (call "IF" [num 1, num 2]) == none

-- Trace compiler result arms and exact two-sided hypbox. In particular,
-- non-NIL non-T values canonicalize to T only in IFF mode.
private def box : Hypbox := ⟨[.var "A", truthTerm], [.var "B"]⟩
#guard checks ctx (trace arithmetic (num 6) 1 false box)
#guard checks ctx (trace arithmetic truthTerm 1 true box)
#guard checks ctx (trace pair truthTerm 2 true)
#guard checks ctx (trace (call "NATP" [num 4]) truthTerm 1 true)
#guard checks ctx (trace (call "NATP" [nilTerm]) nilTerm 1 true)
#guard !(trace arithmetic (num 6) 1 true).sourceGuard ctx
#guard !(trace arithmetic truthTerm 1 false).sourceGuard ctx
#guard !(trace arithmetic truthTerm 1 true ⟨[call "CAR" []], []⟩).sourceGuard ctx
#guard (trace arithmetic truthTerm 1 true).sourceGuard { ctx with theorems := [] }
#guard (level.check { ctx with theorems := [] } (trace arithmetic truthTerm 1 true)).isNone
#guard (reduce { ctx with theorems := [] } (trace arithmetic truthTerm 1 true)).isNone

#print axioms Evaluation.run
#print axioms EvaluatedArguments.run
#print axioms eval
#print axioms Evaluation.appeal_accepted
#print axioms Step.sourceGuard_fields
#print axioms Step.sourceGuard_iff
#print axioms Step.Result.appeal_accepted
#print axioms proofFacts_of_guard
#print axioms reduce_accepted
#print axioms level_refines
#print axioms level_contract

end Silmaril.Milawa.Level8.Ground
