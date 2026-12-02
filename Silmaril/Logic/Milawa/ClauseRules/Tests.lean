module

import Silmaril.Logic.Milawa.ClauseRules.Thms
import Silmaril.Logic.Milawa.ClauseRules.Frontier.Thms
import Silmaril.Logic.Milawa.ClauseRules.Level7.Thms
import Silmaril.Logic.Milawa.Builders.Thms
import Silmaril.Logic.Milawa.Level1.Thms
import Silmaril.Logic.Milawa.Level2.Thms
import Silmaril.Logic.Milawa.Level6.Thms
-- Reduce the concrete predecessor recipe table in the kernel fixture.
import all Silmaril.Logic.Milawa.Level2.Rules.Defs

open Silmaril.Milawa
open Silmaril.Milawa.Builders
open Silmaril.Milawa.ClauseRules

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"
private def d : Term := .var "D"
private def e : Term := .var "E"
private def quoteT : Term := .quote .truth
private def f (x : Term) : Term := .call "F" (.cons x .nil)
private def args (x y : Term) : Arguments := .cons x (.cons y .nil)
private def eql (lhs rhs : Term) : Term := .call "EQUAL" (args lhs rhs)
private def iffTerm (lhs rhs : Term) : Term := .call "IFF" (args lhs rhs)

private def ctx : Context where
  arities := [("NOT", 1), ("EQUAL", 2), ("IFF", 2), ("IF", 3), ("F", 1), ("G", 2)]
  axioms := [Source.reflexivity, Source.ifNil, Source.ifNotNil]
  theorems := [Source.symmetry, Source.transitivity]

private theorem normal : NormalArities ctx := by constructor <;> decide

private theorem basis : FactorBasis ctx :=
  ⟨⟨by decide, by decide, by decide⟩, by decide, by decide⟩

private def factorTag := "CLAUSE.FACTOR-BLDR"
private def simpleTag := "CLAUSE.SIMPLE-SPLIT-BLDR"
private def limitedTag := "CLAUSE.SIMPLE-LIMSPLIT-BLDR"
private def level7Tag := "CLAUSE.SPLIT-BLDR"

private def duplicateAssignment : Assignment := [(a, true), (a, false), (b, false)]
private def nested : Term := ifTerm (ifTerm a b c) d e
private def duplicateClaim : Formula := .por
  (.por (.pequal a nilTerm) (.por (literal a) (literal b))) (.pequal nested e)
private def duplicateExtras : Option FactorExtras := some ⟨nested, duplicateAssignment⟩

-- Lookup uses the factored test and the first binding for repeated keys.
example : factor duplicateAssignment nested = e := by decide +kernel
example : factorCheck ctx factorTag duplicateClaim [] duplicateExtras = true := by decide +kernel
example : ∃ appeal, Level1.level.Accepts ctx appeal duplicateClaim :=
  factorCheck_witness basis normal (by decide +kernel : factorCheck ctx factorTag duplicateClaim []
    duplicateExtras = true)

example : factor [(a, false)] (ifTerm a b c) = c := by decide +kernel
example : factor [(a, true)] (ifTerm d (ifTerm a b c) e) =
    ifTerm d b e := by decide +kernel
example : factor [(a, true)] (f (ifTerm a b c)) = f b := by decide +kernel
example : factor [(a, true)] (Term.quote (.nat 5)) = .quote (.nat 5) := by decide +kernel

-- Dual substitution traverses nested lambda actuals and preserves both bodies.
private def lambdaBody : Term := .lambda ["Y"] (f (.var "Y")) (.cons (.var "X") .nil)
private def lam : Term := .lambda ["X"] lambdaBody (.cons (ifTerm a b c) .nil)
private def factoredLam : Term := .lambda ["X"] lambdaBody (.cons b .nil)
private def lambdaClaim : Formula := .por (.pequal a nilTerm) (.pequal lam factoredLam)

example : factor [(a, true)] lam = factoredLam := by decide +kernel
example : factorCheck ctx factorTag lambdaClaim [] (some ⟨lam, [(a, true)]⟩) = true :=
  by decide +kernel
example : ∃ appeal, Level1.level.Accepts ctx appeal lambdaClaim :=
  factorCheck_witness basis normal (by decide +kernel :
    factorCheck ctx factorTag lambdaClaim [] (some ⟨lam, [(a, true)]⟩) = true)

-- Guards depend on the typed source shape and arities. Context entries are
-- checked by the separate proof interface.
example : factorCheck {ctx with axioms := [], theorems := []}
    factorTag duplicateClaim [] duplicateExtras = true := by decide +kernel
example : factorCheck ctx "OTHER" duplicateClaim [] duplicateExtras = false := by decide +kernel
example : factorCheck ctx factorTag duplicateClaim [duplicateClaim] duplicateExtras = false :=
  by decide +kernel
example : factorCheck ctx factorTag duplicateClaim [] none = false := by decide +kernel
example : factorCheck ctx factorTag duplicateClaim [] (some ⟨nested, []⟩) = false :=
  by decide +kernel
example : factorCheck ctx factorTag (.pequal nested e) [] duplicateExtras = false := by decide +kernel
example : factorCheck {ctx with arities := [("IF", 2)]}
    factorTag duplicateClaim [] duplicateExtras = false := by decide +kernel
example : factorCheck ctx factorTag (.por (.pequal (.call "MISSING" .nil) nilTerm) (.pequal a a))
    [] (some ⟨a, [(.call "MISSING" .nil, true)]⟩) = false := by decide +kernel

-- Source splitter has no traversal cap. Order matters when an arm recurses
-- into two residuals and when the finite source cutoff is reached.
example : [notTerm a, ifTerm a nilTerm quoteT, eql nilTerm a, eql a nilTerm,
    iffTerm nilTerm a, iffTerm a nilTerm].map negativeGuts =
    List.replicate 6 (some a) := by decide +kernel
example : splitFrontier none [a, eql nilTerm b] [] = [[notTerm b, a]] := by decide +kernel
example : splitFrontier none [notTerm (iffTerm nilTerm a), b] [] = [[b, a]] := by decide +kernel
example : splitFrontier none [ifTerm a b c] [] = [[b, notTerm a], [c, a]] := by decide +kernel
example : splitFrontier none [notTerm (ifTerm a b c)] [] =
    [[notTerm b, notTerm a], [notTerm c, a]] := by decide +kernel
example : splitFrontier (some 1) [ifTerm a a c] [] = [[c, a]] := by decide +kernel
example : splitFrontier (some 1) [ifTerm a b (notTerm a)] [] = [[b, notTerm a]] := by decide +kernel
example : splitFrontier (some 1) [ifTerm a a (notTerm a)] [] = [] := by decide +kernel
example : trivialBranch a b [notTerm b] [] = true := by decide +kernel
example : trivialBranch a b [] [notTerm a] = true := by decide +kernel
example : splitFrontier none [ifTerm a (ifTerm d b c) e] [] =
    [[c, d, notTerm a], [b, notTerm d, notTerm a], [e, a]] := by decide +kernel
example : splitFrontier (some 1) [ifTerm a (ifTerm d b c) e] [] =
    [[notTerm a, ifTerm d b c], [a, e]] := by decide +kernel

private def simpleClaim := literal (ifTerm a b c)
private def left := Formula.por (literal b) (literal (notTerm a))
private def right := Formula.por (literal c) (literal a)

example : simpleSplitCheck ctx simpleTag simpleClaim [left, right] (some [ifTerm a b c]) =
    true := by decide +kernel
example : simpleSplitCheck ctx simpleTag simpleClaim [right, left] (some [ifTerm a b c]) =
    false := by decide +kernel
example : simpleSplitCheck ctx simpleTag simpleClaim [left] (some [ifTerm a b c]) =
    false := by decide +kernel
example : simpleLimsplitCheck ctx limitedTag simpleClaim [simpleClaim] (some ⟨[ifTerm a b c], 0⟩) =
    true := by decide +kernel

-- The two currently established splitter proof cases consume Level 1 derivations.
private def orderedClaim := Formula.por (literal a) (.por (literal b) (literal c))
private def reversedClaim := Formula.por (literal c) (.por (literal b) (literal a))
private def groupedClaim := Formula.por (.por (literal b) (literal a)) (literal c)
private def props : Context := {ctx with theorems := [groupedClaim, simpleClaim]}
private def level2Child : Level1.Appeal :=
  .node (.ofName "BUILD.COMMUTE-OR") reversedClaim [.node .theorem groupedClaim [] .none] .none

example : Level1.Derives props orderedClaim := by
  apply simpleSplit_default_derives
    (clause := [a, b, c]) (children := [reversedClaim]) (accepted := by decide +kernel)
  · simp [a, b, c, negativeGuts, ifParts]
  · intro f member
    have hf : f = reversedClaim := List.mem_singleton.1 member
    subst f
    apply Level2.level_contract (input := level2Child)
    change Level2.level.check props level2Child = some reversedClaim
    decide +kernel

example : Level1.Derives props simpleClaim := by
  apply simpleLimsplit_zero_derives
    (clause := [ifTerm a b c]) (children := [simpleClaim]) (accepted := by decide +kernel)
  intro f member
  have hf : f = simpleClaim := List.mem_singleton.1 member
  subst f
  apply Level1.level_contract (input := .node .theorem simpleClaim [] .none)
  change Level1.level.check props (.node .theorem simpleClaim [] .none) = some simpleClaim
  decide +kernel

-- The source budget is the only limit. In unlimited mode a nested test
-- can require successive lifting passes.
example : Level7.simpleTests (ifTerm (ifTerm a b c) (ifTerm a c d) (ifTerm e c d)) =
    [a, a, e] := by decide +kernel
example : Level7.liftTerm none (f (ifTerm a b c)) = ifTerm a (f b) (f c) :=
  by decide +kernel
example : Level7.liftTerm (some 1) (.call "G" (args (ifTerm a b c) (ifTerm d b c))) =
    ifTerm a (.call "G" (args b (ifTerm d b c))) (.call "G" (args c (ifTerm d b c))) :=
  by decide +kernel
example : Level7.residuals ⟨true, 0, 0, [d, e]⟩ = [[d, e]] := by decide +kernel
example : Level7.residuals ⟨false, 0, 0, [d, e]⟩ = [[e, d]] := by decide +kernel

private def multiPass := f (ifTerm (ifTerm a b c) d e)
private def multiLifted := ifTerm a (ifTerm b (f d) (f e)) (ifTerm c (f d) (f e))

example : Level7.liftTerm none multiPass = multiLifted := by decide +kernel
example : Level7.liftTerm (some 100) multiPass = multiLifted := by decide +kernel
example : Level7.liftTerm (some 0) multiPass = multiPass := by decide +kernel

example : cleanFrontier [[quoteT, b], [a, notTerm a],
      [nilTerm, a, b, a, notTerm quoteT, eql nilTerm c], [a, d], [d]] =
    [[b, a, notTerm c], [d]] := by decide +kernel
example : cleanFrontier [[a,b], [b,a], [a,b,c]] = [[b,a]] := by decide +kernel
example : cleanFrontier [[quoteT], [nilTerm], [a,a]] = [[quoteT], [nilTerm], [a,a]] :=
  by decide +kernel

private def liftedLeft := Formula.por (literal (f b)) (literal (notTerm a))
private def liftedRight := Formula.por (literal (f c)) (literal a)

example : Level7.check ctx level7Tag (literal (f (ifTerm a b c))) [liftedLeft, liftedRight]
    (some ⟨true, 0, 0, [f (ifTerm a b c)]⟩) = true := by decide +kernel
example : Level7.check ctx level7Tag (literal nilTerm) [literal nilTerm]
    (some ⟨false, 0, 0, [nilTerm]⟩) = true := by decide +kernel

#print axioms factorFormula_iff
#print axioms factorCheck_iff
#print axioms factorCheck_derives
#print axioms factorCheck_witness
#print axioms Disjunction.deriveOfSubset
#print axioms Disjunction.deriveOfSameLeaves
#print axioms simpleSplit_default_derives
#print axioms simpleLimsplit_zero_derives

#print axioms Level7.unlimited_pass_decreases
#print axioms Level7.limited_pass_decreases
#print axioms Level7.liftUnlimited_lifted

private def sourceContext (premises : List Formula) : Context := {
  ctx with axioms := Level6.Source.axiomGates, theorems := Level6.Source.theoremGates ++ premises }

private theorem sourceReady (premises : List Formula) : Level6.SourceContext (sourceContext premises) :=
  ⟨fun _ h => h, fun _ h => List.mem_append_left _ h,
    ⟨normal.notArity, normal.equalArity, normal.iffArity, normal.ifArity⟩⟩

example : Level1.Derives (sourceContext [groupedClaim]) orderedClaim := by
  apply Level6.simpleSplit_derives (sourceReady [groupedClaim])
    (method := simpleTag) (extras := some [a, b, c]) (children := [reversedClaim])
    (accepted := by decide +kernel)
  intro formula member
  obtain rfl := List.mem_singleton.1 member
  apply Level2.level_contract (input := level2Child)
  change Level2.level.check (sourceContext [groupedClaim]) level2Child = some reversedClaim
  decide +kernel

private theorem level7Witness (claim : Formula) (premises : List Formula) (extras : Level7.Extras)
    (accepted : Level7.check (sourceContext premises) level7Tag claim premises (some extras) =
      true)
    (checked : ∀ f ∈ premises, Level1.level.check (sourceContext premises)
      (.node .theorem f [] .none) = some f) :
    ∃ witness, Level1.level.Accepts (sourceContext premises) witness claim :=
  Level7.check_witness (sourceReady premises) accepted
    (fun f m => Level1.level_contract (checked f m))

private def liftedInput := f (ifTerm a b c)
private def liftedChildren := [liftedLeft, liftedRight]

example : ∃ witness, Level1.level.Accepts (sourceContext liftedChildren) witness
    (literal liftedInput) := by
  apply level7Witness _ liftedChildren ⟨true, 0, 0, [liftedInput]⟩ (by decide +kernel)
  intro f m
  simp only [liftedChildren, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> decide +kernel

example : ∃ witness, Level1.level.Accepts (sourceContext liftedChildren) witness
    (literal liftedInput) := by
  apply level7Witness _ liftedChildren ⟨true, 100, 0, [liftedInput]⟩ (by decide +kernel)
  intro f m
  simp only [liftedChildren, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl <;> decide +kernel

example : Level7.check (sourceContext liftedChildren) level7Tag (literal liftedInput)
    liftedChildren.reverse (some ⟨true, 0, 0, [liftedInput]⟩) = false := by decide +kernel

example : ∃ witness, Level1.level.Accepts (sourceContext []) witness
    (.por (literal a) (literal (notTerm a))) := by
  apply level7Witness _ [] ⟨false, 0, 0, [a, notTerm a]⟩ (by decide +kernel)
  simp

example : ∃ witness, Level1.level.Accepts (sourceContext [literal a]) witness
    (.por (literal a) (.por (literal nilTerm) (literal a))) := by
  apply level7Witness _ [literal a] ⟨false, 0, 0, [a, nilTerm, a]⟩ (by decide +kernel)
  intro f m
  obtain rfl := List.mem_singleton.1 m
  decide +kernel

example : ∃ witness, Level1.level.Accepts (sourceContext [literal nilTerm]) witness
    (literal nilTerm) := by
  apply level7Witness _ [literal nilTerm] ⟨false, 0, 0, [nilTerm]⟩ (by decide +kernel)
  intro f m
  obtain rfl := List.mem_singleton.1 m
  decide +kernel

example : Level7.step Level1.step (sourceContext [literal a]) .theorem (literal a) []
    (.inherited (.inherited .none)) = true := by decide +kernel

example : Level7.step (Prior := Unit) (fun _ _ _ _ _ => true) (sourceContext [])
    (.ofName level7Tag) (literal a) [] (.inherited (.inherited ())) = false := by decide +kernel

#print axioms Level7.liftTerm_derives
#print axioms Level7.check_iff
#print axioms Level7.check_derives
#print axioms Level7.check_witness
#print axioms Level7.step_derives
