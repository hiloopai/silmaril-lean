module

import Silmaril.Logic.Milawa.Level5.Thms

namespace Silmaril.Milawa.Level5.Tests

open Fixed (Conditional Relation IfRule Split conditional negated)
open EqualityTrace (Trace Hypbox)
open Formula (pequal por pnot)

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def z : Term := .var "Z"
private def zero : Term := .quote (.nat 0)
private def one : Term := .quote (.nat 1)
private def two : Term := .quote (.nat 2)
private def p : Formula := pequal x x
private def q : Formula := pequal truth nil

private def seed : Context where
  arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3), ("F", 2)]
  axioms := Source.axioms
  theorems := Source.theorems

private def axiomLeaf (f : Formula) : Appeal := .node .axiom f [] .none

private def fixture (f : Formula) (premises : List Formula) (extras : Extras) :
    Formula × List Formula × Extras := (f, premises, extras)

private def checked (ctx : Context) (input : Appeal) : Bool :=
  level.check ctx input == some input.claim

private def run (name : String) (f : Formula) (ps : List Formula) (extra : Extras) : Bool :=
  checked { seed with axioms := seed.axioms ++ ps }
    (.node (Level1.Method.ofName name) f (ps.map axiomLeaf) extra)

private def primary (r : Relation) (a b : Term) : Trace :=
  .node (if r == .equal then "PRIMARY" else "DIRECT-IFF") r a b [] true

private def assumes (r : Relation) (a b : Term) : Term := negated (call r.name [a, b])

private def traceFixture (contradiction : Bool) : Formula × List Formula × Extras :=
  if contradiction then
    let hyp := assumes .equal nil zero
    fixture (literal hyp) [] (.eqtrace (primary .equal zero nil) ⟨[hyp], []⟩)
  else
    let t : Trace := .node "SECONDARY" .equal nil x [] true
    fixture (por (por (literal y) (literal x)) t.equation) [] (.eqtrace t ⟨[y], [x]⟩)

private def updateFixture (k : ClauseUpdate.Kind) : Formula × List Formula × Extras :=
  let side := if k == .disjoined then some p else none
  let row := if k == .iff then equation "IFF" else pequal
  fixture (withDisjunct side (clause x [y, x]))
    ([clause y [z, y], row x y, row y z, row x y].map (withDisjunct side)) .none

private def lambdaFixture (disjoined : Bool) : Formula × List Formula × Extras :=
  let body := Term.lambda ["Z"] z (.cons (call "F" [x, y]) .nil)
  let side := if disjoined then some p else none
  fixture (withDisjunct side (Lambda.equationOf ["X", "Y"] body [(x, y), (y, z)]))
    ([pequal x y, pequal y z].map (withDisjunct side)) (.lambdaArgs ["X", "Y"] body)

private def splitFixture (withSuffix : Bool) : Formula × List Formula × Extras :=
  let d : Split := ⟨x, y, z, truth, p, if withSuffix then some q else none⟩
  fixture d.result d.premises .none

private def conditionalFixture (r : IfRule) (rel : Relation) (disjoined : Bool) :
    Formula × List Formula × Extras :=
  let d : Conditional := ⟨x, y, z, zero, one, two⟩
  let side := if disjoined then some (por p q) else none
  fixture (withDisjunct side (d.result r rel)) ((d.premises r rel).map (withDisjunct side)) .none

private def each (rule : Rule) : Formula × List Formula × Extras :=
  match rule with
  | .equalityTrace c => traceFixture c
  | .clauseUpdate k => updateFixture k
  | .lambda disjoined => lambdaFixture disjoined
  | .split withSuffix => splitFixture withSuffix
  | .conditional r rel disjoined => conditionalFixture r rel disjoined

example : dispatcher.length = 25 := by decide
example : (dispatcher.map Prod.fst).Nodup := by decide
example : (dispatcher.all fun (name, rule) =>
    let (f, fs, e) := each rule
    run name f fs e) = true := by decide

example : Source.axioms.length = 6 ∧ Source.theorems.length = 40 := by decide

example : checkContext { seed with arities := seed.arities ++ [("IF", 4)] } = true := by decide
example : checkContext { seed with arities := ("IF", 4) :: seed.arities } = false := by decide
example : (Source.axioms.all fun f =>
    !checkContext { seed with axioms := seed.axioms.filter (· != f) }) = true := by decide
example : (Source.theorems.all fun f =>
    !checkContext { seed with theorems := seed.theorems.filter (· != f) }) = true := by decide

private def nullary : Appeal :=
  .node (.unsupported "BUILD.LAMBDA-PEQUAL-BY-ARGS") (Lambda.equationOf [] truth []) []
    (.lambdaArgs [] truth)

-- The fallback receives immediate conclusions and its child is checked at Level 5.
private def oldParent : Appeal := .node .expansion (por p nullary.claim) [nullary] .none

example : checked seed oldParent = true := by decide
example : Level1.Derives seed oldParent.claim :=
  level_contract
    (show level.check seed oldParent = some oldParent.claim by decide)
example : (level.check { seed with theorems := [] } oldParent).isNone = true := by decide
example : (level.check seed (.node .expansion (por p nullary.claim) [
    .node (.unsupported "UNKNOWN") nullary.claim [] (.lambdaArgs [] truth)] .none)).isNone = true := by
  decide

-- The cutoff swaps the box's two literals. Generic subset carries a
-- separate Level 3 payload through the same Level 5 fallback.
private def hyp : Term := negated nil
private def cutoffClaim : Formula := clause hyp [x]

private def contradictionLeaf (extras : Extras) : Appeal :=
  .node (.ofName "RW.EQTRACE-CONTRADICTION-BLDR") (clause x [hyp]) [] extras

private def contradictionExtras : Extras := .eqtrace (.node "NEGATIVE-IFF" .iff nil truth [] true) ⟨[x], [hyp]⟩

private def cutoff (todoProper : Bool) (child : Appeal) : Appeal :=
  .node (.ofName Level4.LimsplitCutoff.methodName) cutoffClaim [child]
    (.inherited (.limsplitCutoff ⟨[hyp], [x], todoProper⟩))

private def subset (child : Appeal) : Appeal :=
  .node (.ofName "BUILD.GENERIC-SUBSET") cutoffClaim [child]
    (.inherited (.inherited (.subset [literal hyp, literal x] [literal hyp, literal x])))

private def lhsEq : Formula := pequal y hyp
private def rhsEq : Formula := pequal z x

private def mixedContext : Context := { seed with axioms := seed.axioms ++ [lhsEq, rhsEq] }

private def mixed (todoProper : Bool) (leafExtras : Extras) : Appeal :=
  .node (.ofName "CLAUSE.UPDATE-CLAUSE-BLDR") (clause y [z])
    [subset (cutoff todoProper (contradictionLeaf leafExtras)), axiomLeaf lhsEq, axiomLeaf rhsEq]
    .none

example : checked mixedContext (mixed true contradictionExtras) = true := by decide
example : checked mixedContext (mixed false contradictionExtras) = false := by decide
example : checked mixedContext (mixed true .none) = false := by decide

example : ∃ witness, Level1.level.Accepts mixedContext witness (clause y [z]) :=
  checked_witness (appeal := mixed true contradictionExtras) (by
    change level.check mixedContext (mixed true contradictionExtras) = some (clause y [z])
    decide)

private def withoutNewTheorem : Context :=
  { seed with theorems := seed.theorems.filter (· != Source.rwEqtraceContradictionLemma1) }

example : checkContext withoutNewTheorem = false ∧
    Level4.checkContext withoutNewTheorem = true := by decide

-- The Level 5 dispatcher leaves all 34 predecessor tags to Level 4.
example : Level4.dispatch.length = 34 := by decide
example : (Level4.dispatch.all fun (tag, _) => (ruleOfMethod (.ofName tag)).isNone) = true := by
  decide

private def traceRule : Level4.RewriteTrace.Rule :=
  { name := "RULE", kind := "REWRITE", hypotheses := [], equiv := "IFF", lhs := x, rhs := truth }

private def traceExtras : Level4.RewriteTrace.Extras := ⟨none, traceRule, [("X", y)]⟩

private def traceContext : Context := { seed with theorems := traceRule.formula :: seed.theorems }

private def rewriteLeaf (extras : Extras) : Appeal :=
  .node (.ofName Level4.RewriteTrace.Mode.plain.tag) traceExtras.goal [] extras

example : checked traceContext (rewriteLeaf (.inherited (.rewriteTrace traceExtras))) = true := by
  decide
example : checked seed (rewriteLeaf (.inherited (.rewriteTrace traceExtras))) = false := by decide
example : checked traceContext (rewriteLeaf .none) = false := by decide

example : (!run "BUILD.LAMBDA-PEQUAL-BY-ARGS" nullary.claim [] .none) = true := by decide
example : (!run "CLAUSE.UPDATE-CLAUSE-BLDR" (literal x) [literal y, pequal x y]
    (.lambdaArgs [] truth)) = true := by decide

private def runTrace (t : Trace) (box : Hypbox) : Bool :=
  match box.formula with
  | none => false
  | some h => run "RW.EQTRACE-BLDR" (por h t.equation) [] (.eqtrace t box)

private def traceBox : Hypbox :=
  ⟨[assumes .equal zero one, assumes .iff one two],
   [assumes .equal zero two, assumes .equal one two]⟩

example : runTrace (.node "TRANS1" .iff zero two
    [primary .equal zero one, primary .iff one two] false) traceBox = true := by decide
example : runTrace (.node "TRANS2" .equal one two
    [primary .equal zero one, primary .equal zero two] true) traceBox = true := by decide
example : runTrace (.node "TRANS3" .equal zero one
    [primary .equal zero two, primary .equal one two] true) traceBox = true := by decide
example : runTrace (.node "WEAKENING" .iff zero one
    [primary .equal zero one] false) traceBox = true := by decide
example : runTrace (.node "WEAKENING" .iff one two
    [primary .iff one two] true) traceBox = true := by decide
example : runTrace (.node "DIRECT-IFF" .iff one two [] false) traceBox = false := by decide
example : runTrace (.node "TRANS1" .equal zero two
    [primary .equal zero one, primary .iff one two] true) traceBox = false := by decide
example : runTrace (primary .equal one zero) traceBox = false := by decide

private def negative : Trace := .node "NEGATIVE-IFF" .iff nil truth [] true

example : run "RW.EQTRACE-CONTRADICTION-BLDR" (literal (negated nil)) []
    (.eqtrace negative ⟨[], [negated nil]⟩) = true := by decide

example : ([negated x, conditional x nil truth, call "EQUAL" [nil, x], call "IFF" [x, nil]].all
    fun term => [Relation.equal, .iff].all fun r =>
      let hyp := conditional (call r.name [x, term]) nil truth
      run "RW.EQTRACE-CONTRADICTION-BLDR" (literal hyp) []
        (.eqtrace (primary r x term) ⟨[hyp], []⟩)) = true := by decide

example : (!Lambda.sourceOk seed false (Lambda.equationOf [] x []) [] [] x) = true := by decide
example : (!Lambda.sourceOk seed false (Lambda.equationOf ["X", "X"] x [(y, z), (x, z)])
    [pequal y z, pequal x z] ["X", "X"] x) = true := by decide
example : (!Lambda.sourceOk seed true (por (literal (call "MISSING" [])) nullary.claim)
    [] [] truth) = true := by decide
example : (!ClauseUpdate.sourceOk .disjoined (por p (literal x))
    [por p (literal y), por q (pequal x y)]) = true := by decide

private def missingArity : Conditional := ⟨x, call "MISSING" [], z, zero, one, two⟩

example : (!Fixed.conditionalOk seed .nilBranch .iff false
    (missingArity.result .nilBranch .iff) (missingArity.premises .nilBranch .iff)) = true := by decide
example : Fixed.conditionalOk seed .trueBranch .iff false
    (missingArity.result .trueBranch .iff) (missingArity.premises .trueBranch .iff) = true := by decide
example : (let (f, fs, _) := conditionalFixture .combined .equal true
  !Fixed.conditionalOk seed .combined .equal true f fs.reverse) = true := by decide

#print axioms localOk
#print axioms checkContext
#print axioms checkContext_iff
#print axioms SourceContext.toLevel4
#print axioms checkContext_iff_level4
#print axioms step_inherited
#print axioms step_inherited_nil
#print axioms accepts_iff
#print axioms local_derives
#print axioms step_derives
#print axioms level_contract
#print axioms checked_witness
#print axioms check_sound

end Silmaril.Milawa.Level5.Tests
