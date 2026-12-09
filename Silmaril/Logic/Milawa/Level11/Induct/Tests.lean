module

import Silmaril.Logic.Milawa.Level11.Induct.Thms
meta import Silmaril.Logic.Milawa.Level11.Induct.Thms

namespace Silmaril.Milawa.Level11.Induct.Tests

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def zero : Term := .quote (.nat 0)
private def one : Term := .quote (.nat 1)
private def two : Term := .quote (.nat 2)
private def nilTerm : Term := .quote .nil
private def truth : Term := .quote .truth

private def call (name : String) (args : List Term) : Term :=
  .call name (Arguments.ofList args)

-- The fixture writes the child clauses using the pinned IF/EQUAL expansions,
-- independently of formulaTerm, childGoals and the Level 1 induction helpers.
private def encEq (a b : Term) : Term := call "EQUAL" [a, b]
private def encNot (a : Term) : Term := call "IF" [a, nilTerm, truth]
private def encOr (a b : Term) : Term := call "IF" [a, truth, b]
private def encLit (a : Term) : Term := encNot (encEq a nilTerm)
private def encClaim (a b : Term) : Term := encOr (encLit a) (encLit b)

private def m (a b : Term) : Term := call "M" [a, b]
private def q : Term := call "Q" [x]
private def r : Term := call "R" [y]
private def kept : Term := call "KEPT" [x]
private def old : Goals := [[x, y], [kept], [y]]
private def extras : Extras :=
  ⟨m x y, [q, r], [[[("X", zero)], [("X", one)]], [[("Y", two)]]]⟩

private def claim : Formula := .por (literal x) (literal y)

private def current : Goals :=
  let f := encClaim x y
  [[encOr f (encOr (encLit q) (encLit r))],
    [encEq (call "ORDP" [m x y]) truth],
    [encOr f (encOr (encNot (encLit q))
      (encOr (encNot (encClaim zero y)) (encNot (encClaim one y))))],
    [encOr f (encOr (encNot (encLit r)) (encNot (encClaim x two)))],
    [encOr (encNot (encLit q)) (encEq (call "ORD<" [m zero y, m x y]) truth)],
    [encOr (encNot (encLit q)) (encEq (call "ORD<" [m one y, m x y]) truth)],
    [encOr (encNot (encLit r)) (encEq (call "ORD<" [m x two, m x y]) truth)],
    [kept], [y]]

private def expectedPremises : List Formula :=
  let decrease a b := Formula.pequal (call "ORD<" [m a b, m x y]) truth
  [.por claim (.por (literal q) (literal r)),
    .pequal (call "ORDP" [m x y]) truth,
    .por claim (.por (.pnot (literal q))
      (.por (.pnot (.por (literal zero) (literal y))) (.pnot (.por (literal one) (literal y))))),
    .por claim (.por (.pnot (literal r)) (.pnot (.por (literal x) (literal two)))),
    .por (.pnot (literal q)) (decrease zero y),
    .por (.pnot (literal q)) (decrease one y),
    .por (.pnot (literal r)) (decrease x two)]

private def childClaims : List Formula := (goalFormulas current).getD []
private def ctx : Context where
  arities := [("IF", 3), ("EQUAL", 2), ("ORDP", 1), ("ORD<", 2),
    ("M", 2), ("Q", 1), ("R", 1), ("KEPT", 1)]
  axioms := formulaAxioms ++ childClaims.take 7
  theorems := [literal kept, literal y]

private def children : List Level1.Appeal :=
  (childClaims.take 7).map (fun f => .node .axiom f [] .none) ++
    [.node .theorem (literal kept) [] .none, .node .theorem (literal y) [] .none]

example : premises claim extras = expectedPremises := by decide
example : sourceStepOk ctx extras old current = true := by decide
example : claim ∉ ctx.axioms ∧ claim ∉ ctx.theorems := by decide
example : Level1.Derives ctx claim := by
  obtain ⟨prior, compiled⟩ := compileStep_complete (ctx := ctx) (extras := extras)
    (old := old) (current := current) (children := children)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨first, rest, goal, _, oldEq, goalEq, _, _, _, derived⟩ := compileStep_induction compiled
  have firstEq : first = [x, y] := (List.cons.inj oldEq).1.symm
  subst first
  have : goal = claim := (Option.some.inj goalEq).symm
  exact this ▸ derived

#guard match compileStep ctx extras old current children with
  | some (result@(.node .induction goal lowered (.induction measure cases)) ::
      .node .theorem firstTail [] .none :: .node .theorem lastTail [] .none :: []) =>
      goal == claim && measure == m x y && cases == extras.cases &&
        lowered.map Level1.Appeal.claim == expectedPremises &&
        firstTail == literal kept && lastTail == literal y &&
        result.checkTree ctx
  | _ => false

-- Wrong goal order, missing goals, wrong proof order and invalid appeals.
example : sourceStepOk ctx extras old current.reverse = false := by decide
example : sourceStepOk ctx extras old (current.drop 1) = false := by decide
example : sourceStepOk ctx extras (current.head! :: old) current = false := by decide
#guard (compileStep ctx extras old current children.reverse).isNone
#guard (compileStep ctx extras old current
  (children.take 7 ++ [.node .axiom (literal kept) [] .none, .node .theorem (literal y) [] .none])).isNone

-- The source checks unused bindings and detects malformed extras before zipping.
private def shortRows : Extras := { extras with substitutions := extras.substitutions.take 1 }
private def badMeasure : Extras := { extras with measure := .var "NIL" }
private def badKey : Extras :=
  { extras with substitutions := [[[("X", zero), ("NIL", zero)], [("X", one)]], [[("Y", two)]]] }
example : shapeOk shortRows old (childGoals claim shortRows ++ old.drop 1) = false := by decide
example : shapeOk badMeasure old (childGoals claim badMeasure ++ old.drop 1) = false := by decide
example : childGoals claim badKey = current.take 7 := by decide
example : shapeOk badKey old current = false := by decide
private def badEnv : Extras :=
  { extras with substitutions := [[[("X", zero), ("UNUSED", call "UNKNOWN" [])],
    [("X", one)]], [[("Y", two)]]] }
example : shapeOk badEnv old current = true := by decide
example : sourceStepOk ctx badEnv old current = false := by decide

-- Builder requirements and checked children are independent of source acceptance.
private def missingAxiom : Context := { ctx with axioms := ctx.axioms.drop 1 }
example : sourceStepOk missingAxiom extras old current = true := by decide
example : Level1.Appeal.checkForest missingAxiom children = true := by decide
#guard (compileStep missingAxiom extras old current children).isNone

-- With an empty row there is still an induction premise and no measure premise.
private def emptyRow : Extras := ⟨x, [q], [[]]⟩
private def ordinal : Term := encEq (call "ORDP" [x]) truth
example : sourceStepOk ctx emptyRow [[x]]
    [[encOr (encLit x) (encLit q)], [ordinal], [encOr (encLit x) (encNot (encLit q))]] = true :=
  by decide

-- With no cases the basis is the original formula, still encoded as a singleton term.
private def noCases : Extras := ⟨x, [], []⟩
example : sourceStepOk ctx noCases [[x]] [[encLit x], [ordinal]] = true := by decide
example : sourceStepOk ctx noCases [] [[encLit x], [ordinal]] = false := by decide
example : sourceStepOk ctx noCases [[]] [[encLit x], [ordinal]] = false := by decide
private def noCasesCtx : Context :=
  { ctx with axioms := formulaAxioms ++ [literal (encLit x), literal ordinal] }
private def noCasesChildren : List Level1.Appeal :=
  [.node .axiom (literal (encLit x)) [] .none, .node .axiom (literal ordinal) [] .none]
#guard (compileStep noCasesCtx noCases [[x]] [[encLit x], [ordinal]] noCasesChildren).any
  (Level1.Appeal.checkForest noCasesCtx)

#print axioms shapeOk
#print axioms Extras.envOk
#print axioms sourceStepOk
#print axioms premises
#print axioms compileStep
#print axioms compileStep_complete
#print axioms compileStep_checked
#print axioms compileStep_induction

end Silmaril.Milawa.Level11.Induct.Tests
