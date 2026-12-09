module

import Silmaril.Logic.Milawa.Level6.Thms
import Silmaril.Logic.Milawa.Level6.Context.Thms
import Silmaril.Logic.Milawa.Builders.Defs

open Silmaril.Milawa
open Silmaril.Milawa.Builders
open Silmaril.Milawa.ClauseRules

namespace Silmaril.Milawa.Level6.Tests

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"
private def d : Term := .var "D"
private def e : Term := .var "E"
private def u : Term := .var "U"

private def fixtureContext (extra : List Formula) : Context :=
  ⟨[("IF",3),("NOT",1),("EQUAL",2),("IFF",2)], [], Source.axiomGates, Source.theoremGates ++ extra⟩

private def clause (head : Term) (tail : List Term := []) : Formula :=
  Level1.disjoin (literal head) (tail.map literal)

private def simple (input : List Term) (claim : Formula) (children : List Formula) :
    Appeal :=
  .node (.ofName "CLAUSE.SIMPLE-SPLIT-BLDR") claim
    (children.map (fun f => .node .theorem f [] (.inherited .none))) (.simpleSplit input)

private def limited (input : List Term) (budget : Nat) (claim : Formula)
    (children : List Formula) : Appeal :=
  .node (.ofName "CLAUSE.SIMPLE-LIMSPLIT-BLDR") claim
    (children.map (fun f => .node .theorem f [] (.inherited .none)))
    (.simpleLimsplit ⟨input, budget⟩)

private theorem witness (child : List Formula) (appeal : Appeal)
    (goal : Formula) (check : level.check (fixtureContext child) appeal = some goal) :
    ∃ lower, Level1.level.Accepts (fixtureContext child) lower goal :=
  checked_witness check

example : Source.axiomGates.length = 6 ∧ Source.theoremGates.length = 41 := by decide +kernel

example : checkContext (fixtureContext []) = true := by decide +kernel

example : Source.axiomGates.all (fun f =>
    !checkContext {fixtureContext [] with axioms := Source.axiomGates.erase f}) = true :=
  by decide +kernel

example : Source.theoremGates.all (fun f =>
    !checkContext {fixtureContext [] with theorems := Source.theoremGates.erase f}) = true :=
  by decide +kernel

example : checkContext {fixtureContext [] with arities := ("NOT", 2) :: (fixtureContext []).arities} =
    false := by decide +kernel

private def ifClaim := clause (ifTerm a b c)
private def ifChildren := [clause b [notTerm a], clause c [a]]

example : ∃ lower, Level1.level.Accepts (fixtureContext ifChildren) lower ifClaim :=
  witness ifChildren (simple [ifTerm a b c] ifClaim ifChildren) ifClaim (by decide +kernel)

private def negIf := Source.equal nilTerm (ifTerm a b c)
private def negChildren := [clause (notTerm b) [notTerm a], clause (notTerm c) [a]]

example : ∃ lower, Level1.level.Accepts (fixtureContext negChildren) lower (clause negIf) :=
  witness negChildren (simple [negIf] (clause negIf) negChildren) _ (by decide +kernel)

private def doubleNeg := notTerm (Source.iff nilTerm a)

example : ∃ lower, Level1.level.Accepts (fixtureContext [clause b [a]]) lower
    (clause doubleNeg [b]) :=
  witness [clause b [a]] (simple [doubleNeg,b] (clause doubleNeg [b]) [clause b [a]]) _
    (by decide +kernel)

example : ∃ lower, Level1.level.Accepts (fixtureContext [clause (notTerm a)]) lower
    (clause (Source.iff a nilTerm)) :=
  witness [clause (notTerm a)] (simple [Source.iff a nilTerm] (clause (Source.iff a nilTerm))
    [clause (notTerm a)]) _ (by decide +kernel)

example : ∃ lower, Level1.level.Accepts (fixtureContext []) lower (clause (ifTerm a a (notTerm a))) :=
  witness [] (simple [ifTerm a a (notTerm a)] (clause (ifTerm a a (notTerm a))) []) _
    (by decide +kernel)

example : ∃ lower, Level1.level.Accepts (fixtureContext [clause c [a]]) lower
    (clause (ifTerm a (.quote .truth) c)) :=
  witness [clause c [a]] (simple [ifTerm a (.quote .truth) c]
    (clause (ifTerm a (.quote .truth) c)) [clause c [a]]) _ (by decide +kernel)

private def mixedClaim := clause d [e, ifTerm a b c, u]
private def mixedChildren := [clause d [e, notTerm a, b, u], clause d [e, a, c, u]]

example : ∃ lower, Level1.level.Accepts (fixtureContext mixedChildren) lower mixedClaim :=
  witness mixedChildren (limited [d,e,ifTerm a b c,u] 1 mixedClaim mixedChildren) mixedClaim
    (by decide +kernel)

example : level.check (fixtureContext mixedChildren)
    (limited [d,e,ifTerm a b c,u] 1 mixedClaim mixedChildren.reverse) = none :=
  by decide +kernel

example : step (fixtureContext [])
    (.ofName "CLAUSE.FACTOR-BLDR") ifClaim [] (.inherited .none) = false := by decide +kernel

private def factorClaim := Formula.por (.pequal a nilTerm) (.pequal (ifTerm a b c) b)

example : ∃ lower, Level1.level.Accepts (fixtureContext []) lower factorClaim :=
  witness [] (.node (.ofName "CLAUSE.FACTOR-BLDR") factorClaim []
    (.factor ⟨ifTerm a b c, [(a,true)]⟩)) _ (by decide +kernel)

private def predecessorOnly : Context :=
  {fixtureContext [] with theorems := Source.theoremGates.erase Source.notOfNotUnderIff}

example : Level5.checkContext predecessorOnly = true ∧ checkContext predecessorOnly = false :=
  by decide +kernel

example : Level5.SourceContext (fixtureContext []) :=
  ((checkContext_iff _).1 (by decide +kernel)).toLevel5

#print axioms SourceContext.toLevel5
#print axioms checkContext_iff_level5
#print axioms proofp_iff
#print axioms accepts_iff
#print axioms check_forest_derives
#print axioms level_contract
#print axioms check_sound
#print axioms checkContext_iff
#print axioms simpleSplitCheck_iff
#print axioms simpleLimsplitCheck_iff
#print axioms simpleSplit_derives
#print axioms simpleLimsplit_derives
#print axioms step_derives
#print axioms step_inherited
#print axioms checked_witness

end Silmaril.Milawa.Level6.Tests
