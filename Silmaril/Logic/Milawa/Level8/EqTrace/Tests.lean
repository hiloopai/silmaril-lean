module

public import Silmaril.Logic.Milawa.Level8.EqTrace.Thms
import all Silmaril.Logic.Milawa.Level8.Inference.Defs

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace Silmaril.Milawa.Level8.EqTrace.Tests

open Level8

private def a : Term := .var "A"
private def b : Term := .var "B"
private def c : Term := .var "C"
private def zero : Term := .quote (.nat 0)
private def one : Term := .quote (.nat 1)

private def encodings : List NegativeEncoding :=
  [.notCall, .ifCall, .equalLeft, .equalRight, .iffLeft, .iffRight]

private def ctx : Context := {
  arities := [("NOT", 1), ("IF", 3), ("EQUAL", 2), ("IFF", 2)]
  axioms := [pequalReflexivity, notDefinition, equalWhenSame, equalWhenDiff]
  theorems := [
    pequalCommutativity, pequalTransitivity, notTruthOrNotNil, notWhenNil, iffTruthWhenNotNil,
    relationNilOrTruth false, relationNilOrTruth true, relationSymmetry false, relationSymmetry true,
    iffFromEqual, relationTransitivity false, relationTransitivity true,
    standardization .equalLeft, standardization .equalRight,
    standardization .iffLeft, standardization .iffRight, notUnequal, iffNotNil,
    .pnot (relation true nilTerm truthTerm)]
}

private def leaf (method : Method) (lhs rhs : Term) (mode : Bool) : Tree :=
  .node method ⟨lhs, rhs, mode⟩ []

private def eqHyp (lhs rhs : Term) : Term := notTerm (binary "EQUAL" lhs rhs)
private def iffHyp (lhs rhs : Term) : Term := notTerm (binary "IFF" lhs rhs)

private def checked (box : Hypbox) (tree : Tree) : Bool :=
  sourceGuard ctx box tree &&
    ((lower ctx box tree).bind (Level1.level.check ctx) == some (tree.ends.formula box))

private def closed (box : Hypbox) (tree : Tree) : Bool :=
  sourceGuard ctx box tree && contradictionGuard tree.ends &&
    (match lowerContradiction ctx box tree with
     | none => false
     | some proof => Level1.level.check ctx proof == box.formula)

private def primary := leaf .primary a b false
private def eqAB := eqHyp a b
private def iffBA := negativeIf (binary "IFF" b a)

example : (checked ⟨[c, eqAB, b], [a, c]⟩ primary) = true := by decide
example : (checked ⟨[c, a], [b, iffBA, c]⟩ (leaf .directIff a b true)) = true := by decide
example : (checked ⟨[a], []⟩ (leaf .secondary nilTerm a false)) = true := by decide
example : (checked ⟨[], [zero, c]⟩ (leaf .secondary zero nilTerm false)) = true := by decide
example : (encodings.all fun kind =>
  checked ⟨[kind.term (binary "EQUAL" b a)], [c]⟩ primary &&
  checked ⟨[c], [kind.term (binary "IFF" a b)]⟩ (leaf .directIff a b true) &&
  checked ⟨[a], [kind.term a, b]⟩ (leaf .negativeIff truthTerm a true)) = true := by decide

example : (  match selectHypothesis .primary primary.ends ⟨[a, eqAB, eqHyp b a, eqAB], [eqAB]⟩ with
  | some (.left (.there head (.here selected tail)) other) =>
    (head == a) && (selected.hypothesis == eqAB) && (tail == [eqHyp b a, eqAB]) && (other == [eqAB])
  | _ => false) = true := by decide

example : ((negative? (binary "IFF" nilTerm nilTerm)) == some (.iffLeft, nilTerm)) = true := by decide
example : (!(sourceGuard ctx ⟨[eqAB], []⟩ (leaf .primary b a false))) = true := by decide
example : (!(sourceGuard ctx ⟨[eqAB], []⟩ (leaf .primary a b true))) = true := by decide
example : (!(sourceGuard ctx ⟨[iffHyp a b], []⟩ primary)) = true := by decide
example : (!(sourceGuard ctx ⟨[eqHyp a a], []⟩ (leaf .primary a a false))) = true := by decide
example : (!(sourceGuard ctx ⟨[], []⟩ primary)) = true := by decide
example : (!(sourceGuard ctx ⟨[eqAB], []⟩ (.node .primary primary.ends [primary]))) = true := by decide
example : (!(sourceGuard ctx ⟨[notTerm one], []⟩ (leaf .negativeIff one truthTerm true))) = true := by decide
example : ((negative? (.call "NOT" (.cons a (.cons b .nil)))).isNone) = true := by decide
example : ((negative? (.call "IF" (.cons a (.cons truthTerm (.cons nilTerm .nil))))).isNone) = true := by decide

private def blockedCtx := { ctx with theorems := ctx.theorems.filter (· != notWhenNil) }
example : (sourceGuard blockedCtx ⟨[eqAB], []⟩ primary) = true := by decide
example : ((lower blockedCtx ⟨[eqAB], []⟩ primary).isNone) = true := by decide
example : (!(sourceGuard { ctx with arities := [("NOT", 1)] } ⟨[eqAB], []⟩ primary)) = true := by decide
-- This secondary proof uses EQUAL and the axiom for EQUAL on identical terms.
example : ((lower { arities := [("EQUAL", 2)], axioms := [equalWhenSame] }
  ⟨[zero], []⟩ (leaf .secondary zero nilTerm false)).isSome) = true := by decide

private def transBox : Hypbox :=
  ⟨[eqAB, iffHyp b c, eqHyp a c], [iffHyp a c, iffHyp b a]⟩

private def mixed := Tree.node .trans1 ⟨a, c, true⟩ [primary, leaf .directIff b c true]
example : (checked transBox mixed) = true := by decide
example : (checked transBox (.node .trans2 ⟨b, c, false⟩ [primary, leaf .primary a c false])) = true := by decide
example : (checked transBox (.node .trans3 ⟨a, b, true⟩
  [leaf .directIff a c true, leaf .directIff b c true])) = true := by decide
example : (checked transBox (.node .weakening ⟨a, b, true⟩ [primary])) = true := by decide
example : (checked transBox (.node .weakening ⟨a, b, true⟩ [leaf .directIff a b true])) = true := by decide
example : (!(sourceGuard ctx transBox (.node .trans1 ⟨a, c, false⟩ [primary, leaf .directIff b c true]))) = true := by decide
example : (!(sourceGuard ctx transBox (.node .trans1 ⟨a, c, true⟩ [leaf .directIff b c true, primary]))) = true := by decide
example : (!(sourceGuard ctx transBox (.node .trans2 ⟨b, c, false⟩ [leaf .primary a c false, primary]))) = true := by decide
example : (!(sourceGuard ctx transBox (.node .trans3 ⟨a, b, true⟩
  [leaf .directIff b c true, leaf .directIff a c true]))) = true := by decide
example : (!(sourceGuard ctx transBox (.node .weakening ⟨a, b, false⟩ [primary]))) = true := by decide
example : (!(sourceGuard ctx transBox (.node .weakening ⟨a, c, true⟩ [primary]))) = true := by decide

example : (encodings.all fun kind =>
  let rhs := kind.term a
  closed ⟨[b, eqHyp a rhs], [c]⟩ (leaf .primary a rhs false) &&
  closed ⟨[b], [iffHyp rhs a, c]⟩ (leaf .directIff a rhs true)) = true := by decide
example : (closed ⟨[eqAB], [iffHyp b (notTerm a)]⟩
  (.node .trans1 ⟨a, notTerm a, true⟩ [primary, leaf .directIff b (notTerm a) true])) = true := by decide
example : (closed ⟨[], [eqHyp zero one]⟩ (leaf .primary zero one false)) = true := by decide
example : (closed ⟨[notTerm nilTerm], [b]⟩ (leaf .negativeIff nilTerm truthTerm true)) = true := by decide
example : ((lowerContradiction ctx transBox mixed).isNone) = true := by decide
example : (!(contradictionGuard ⟨a, notTerm b, true⟩)) = true := by decide
example : (!(contradictionGuard ⟨zero, zero, false⟩)) = true := by decide

-- Separate term-order discriminators cover each priority and the lambda-body tie break.
example : (termLess zero nilTerm) = true := by decide
example : (termLess nilTerm truthTerm) = true := by decide
example : (termLess (.quote (.nat 20)) (.quote (.cons (.nat 20) .nil))) = true := by decide
example : (termLess (.quote (.nat 1)) (.quote (.symbol "A"))) = true := by decide
example : (termLess (binary "EQUAL" zero one) a) = true := by decide
example : (termLess (binary "IFF" a zero) (binary "EQUAL" a b)) = true := by decide
example : (termLess (binary "IFF" zero zero) (binary "EQUAL" zero one)) = true := by decide
example : (termLess (binary "EQUAL" a zero) (binary "IFF" a zero)) = true := by decide
example : (termLess (.lambda ["A", "B"] a (Arguments.ofList [zero, one]))
  (.lambda ["A", "B"] b (Arguments.ofList [zero, one]))) = true := by decide
example : (!(termLess a a)) = true := by decide

#print axioms term_less_asymm
#print axioms ordered_of_guard
#print axioms ordered_hypothesis_spec
#print axioms OrderedHypothesis.formula_eq
#print axioms Transitivity.guard_spec
#print axioms negative_term
#print axioms Recipe.witness_accepted
#print axioms compile_step_of_guard
#print axioms prepare_of_guard
#print axioms lower_of_prepared
#print axioms guard_has_box
#print axioms witness_of_guard
#print axioms lower_spec
#print axioms derives_of_lower
#print axioms refute_relation_of_guard
#print axioms prepare_contradiction_of_guard
#print axioms lower_contradiction_of_prepared
#print axioms contradiction_witness_of_guard
#print axioms lower_contradiction_spec
#print axioms derives_of_lower_contradiction

end Silmaril.Milawa.Level8.EqTrace.Tests
