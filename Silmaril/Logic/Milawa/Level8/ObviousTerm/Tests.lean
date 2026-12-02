module

import Silmaril.Logic.Milawa.Level8.ObviousTerm.Thms
import Silmaril.Logic.Milawa.Level8.Thms
import all Silmaril.Logic.Milawa.Level8.Inference.Defs
import all Silmaril.Logic.Milawa.Level8.TraceStep.Defs
import all Silmaril.Logic.Milawa.Level8.Witness.Defs

open Silmaril.Milawa
open Silmaril.Milawa.Level8
open Silmaril.Milawa.Level8.Inference (notTOrNotNil)

private def smallContext : NonquotedObvious → Context
  | .notNil =>
    { arities := [("NOT", 1), ("IF", 3)], axioms := [definitionOfNot]
      theorems := [transitivityOfPequal, notTOrNotNil] }
  | .ifNil => { arities := [("IF", 3)], theorems := [notTOrNotNil] }
  | .equalNil => { arities := [("EQUAL", 2)], theorems := [notTOrNotNil] }
  | .iffNil => { arities := [("IFF", 2)], theorems := [reflexivityOfIff, notTOrNotNil] }

private def checksLiteral (form : NonquotedObvious) : Bool :=
  Level1.level.check (smallContext form) (obviousWitness form.term) == some (literal form.term)

example : checksLiteral .notNil = true := by decide
example : checksLiteral .ifNil = true := by decide
example : checksLiteral .equalNil = true := by decide
example : checksLiteral .iffNil = true := by decide
example : obvious (notTerm truthTerm) = false := by decide
example : obvious (ifTerm nilTerm truthTerm nilTerm) = false := by decide
example : obvious (binary "EQUAL" nilTerm truthTerm) = false := by decide
example : obvious (binary "IFF" truthTerm nilTerm) = false := by decide
example : obvious (.call "NOT" (.cons nilTerm (.cons nilTerm .nil))) = false := by decide

private def box : Hypbox := ⟨[], [.var "H"]⟩
private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"

private def forcedTrue (condition : Term) : Trace :=
  .leaf ⟨box, condition, truthTerm, true⟩ .force

private def reflexive (term : Term) : Trace :=
  .leaf ⟨box, term, term, true⟩ .fail

private def forceThen (condition : Term) (selected : Trace) : Trace :=
  .specialIf ⟨box, ifTerm condition selected.header.lhs nilTerm, selected.header.rhs, true⟩
    (.truth nilTerm .truth) (forcedTrue condition) selected

private def stepOf (trace : Trace) : CcStep := ⟨trace.header.lhs, box, .rewrite trace⟩

private def closedHead (form : NonquotedObvious) : CcStep :=
  stepOf (forceThen a (forceThen b (reflexive form.term)))

private def earlierStep (form : NonquotedObvious) : CcStep :=
  stepOf (forceThen c (forceThen b (reflexive (closedHead form).term)))

private def forceOrder : List Formula :=
  [a, c, b].map fun condition => (forcedTrue condition).formula

private def leaf (claim : Formula) : Level1.Appeal := .node .theorem claim [] .none

private def contextWith (premises : List Formula) : Context :=
  { arities := [("EQUAL", 2), ("IFF", 2), ("IF", 3), ("NOT", 1)]
    axioms := [definitionOfNot, equalWhenSame]
    theorems := [reflexivityOfIff, relationReflexivity true, transitivityOfPequal,
      ifSpecialcaseSchema true true, iffTWhenNotNil, iffTWhenNil, transitivityOfIff, notTOrNotNil] ++ premises }

private theorem arities (premises : List Formula) : TraceArities (contextWith premises) :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem literalFacts (premises : List Formula) : LiteralSubstitutionFacts (contextWith premises) := by
  constructor <;> exact List.mem_append_left _ (by decide)

private theorem nonquotedFacts (form : NonquotedObvious) (premises : List Formula) :
    ObviousFacts (contextWith premises) form.term := by
  have fact : form.Facts (contextWith premises) := by
    constructor
    · exact List.mem_append_left _ (by decide)
    · cases form with
      | notNil => exact ⟨rfl, by simp [contextWith], List.mem_append_left _ (by decide)⟩
      | ifNil => trivial
      | equalNil => trivial
      | iffNil => exact List.mem_append_left _ (by decide)
  cases form <;> exact ⟨_, rfl, fact⟩

private theorem forcedTraceFacts (p q term : Term) (premises : List Formula) :
    (forceThen p (forceThen q (reflexive term))).contextFacts (contextWith premises) := by
  have branch : (IfBranch.truth nilTerm .truth).facts (contextWith premises) true :=
    ⟨List.mem_append_left _ (by decide), fun _ => ⟨by simp [contextWith], List.mem_append_left _ (by decide)⟩⟩
  have reflexivity : relationReflexivity true ∈ (contextWith premises).theorems :=
    List.mem_append_left _ (by decide)
  exact ⟨branch, trivial, branch, trivial, reflexivity⟩

private theorem headFacts (form : NonquotedObvious) (premises : List Formula) :
    (closedHead form).rewriteFacts (contextWith premises) :=
  ⟨forcedTraceFacts _ _ _ _, literalFacts _, fun _ => nonquotedFacts form premises⟩

private theorem tailFacts (form : NonquotedObvious) (premises : List Formula) :
    (earlierStep form).rewriteFacts (contextWith premises) := by
  refine ⟨forcedTraceFacts _ _ _ _, literalFacts _, ?_⟩
  intro accepted
  cases form <;> contradiction

example (form : NonquotedObvious) : (closedHead form).residualGoal = none := by
  cases form <;> rfl

example (form : NonquotedObvious) :
    (ccstepPremises (closedHead form) [earlierStep form]).ordered = forceOrder := by
  cases form <;> decide

example (form : NonquotedObvious) :
    ∃ proof, compileCcsteps (contextWith forceOrder) (closedHead form) [earlierStep form]
        (forceOrder.map leaf) = some proof ∧
      Level1.level.Accepts (contextWith forceOrder) proof (earlierStep form).originalGoal :=
  compileCcsteps_of_guard (by cases form <;> decide) (arities _) (by
    intro step mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact headFacts form _
    · exact tailFacts form _) (by decide)

private def checksChain (form : NonquotedObvious) : Bool :=
  let tail := earlierStep form
  (compileCcsteps (contextWith forceOrder) (closedHead form) [tail] (forceOrder.map leaf)).map
    Level1.Appeal.claim == some tail.originalGoal

set_option maxRecDepth 4096 in
example : checksChain .notNil = true := by decide

example : (ccstepsAppeal (closedHead .notNil) [earlierStep .notNil]
    (forceOrder.reverse.map leaf)).sourceGuard (contextWith forceOrder) = false := by decide

private def openPremises : List Formula :=
  [(closedHead .notNil).originalGoal, (forcedTrue c).formula, (forcedTrue b).formula]

example : (ccstepPremises (earlierStep .notNil) []).ordered = openPremises := by decide

example :
    ∃ proof, compileCcsteps (contextWith openPremises) (earlierStep .notNil) []
        (openPremises.map leaf) = some proof ∧
      Level1.level.Accepts (contextWith openPremises) proof (earlierStep .notNil).originalGoal :=
  compileCcsteps_of_guard (by decide) (arities _) (by
    intro step mem
    have eq : step = earlierStep .notNil := by simpa using mem
    exact eq.symm ▸ tailFacts .notNil _) (by decide)

example : (ccstepsAppeal (earlierStep .notNil) []
    (openPremises.reverse.map leaf)).sourceGuard (contextWith openPremises) = false := by decide

#print axioms negativeNil_iff
#print axioms NonquotedObvious.witness_accepted
#print axioms obvious_witness_accepted
#print axioms compileCcsteps_of_guard
#print axioms compileCcsteps_spec
