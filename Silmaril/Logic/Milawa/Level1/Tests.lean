module

import Silmaril.Logic.Milawa.Level1.Thms

namespace Silmaril.Milawa.Tests

open Level1

private def call (name : String) (args : List Term) : Term :=
  .call name (Arguments.ofList args)

private def x : Term := .var "X"
private def y : Term := .var "Y"
private def zero : Term := .quote (.nat 0)
private def one : Term := .quote (.nat 1)
private def a : Formula := .pequal x x
private def b : Formula := .pequal zero zero
private def c : Formula := .pequal one one
private def base : Formula := .pequal (call "+" [zero, one]) one
private def beta : Formula := .pequal (.lambda ["X"] x (.cons y .nil)) y

private def seed : Context where
  arities := [("+", 2), ("F", 2), ("ORDP", 1), ("ORD<", 2)]
  axioms := [a, .por a (.por b c), .por a b, .por (.pnot a) c, .por b b]
  theorems := [c]

private def leaf (method : Method) (f : Formula) : Appeal :=
  .node method f [] .none

private def ax (f : Formula) : Appeal := leaf .axiom f

private def checks (ctx : Context) (appeal : Appeal) : Bool :=
  level.check ctx appeal == some appeal.claim

example : (["AXIOM", "THEOREM", "PROPOSITIONAL-SCHEMA", "FUNCTIONAL-EQUALITY", "BETA-REDUCTION",
    "EXPANSION", "CONTRACTION", "ASSOCIATIVITY", "CUT", "INSTANTIATION", "INDUCTION",
    "BASE-EVAL"].map Method.ofName) =
    [.axiom, .theorem, .propositionalSchema, .functionalEquality, .betaReduction,
      .expansion, .contraction, .associativity, .cut, .instantiation, .induction, .baseEval] := by
  decide

example : (checks seed (ax a)) = true := by decide
example : (checks seed (leaf .theorem c)) = true := by decide
example : (checks seed (leaf .propositionalSchema (.por (.pnot a) a))) = true := by decide
example : (checks seed (leaf .functionalEquality
  (.por (.pnot (.pequal x y)) (.por (.pnot (.pequal zero one))
    (.pequal (call "F" [x, zero]) (call "F" [y, one])))))) = true := by decide
example : (checks seed (leaf .betaReduction beta)) = true := by decide
example : (checks seed (.node .expansion (.por b a) [ax a] .none)) = true := by decide
example : (checks seed (.node .contraction b [ax (.por b b)] .none)) = true := by decide
example : (checks seed (.node .associativity (.por (.por a b) c) [ax (.por a (.por b c))] .none)) = true := by decide
example : (checks seed (.node .cut (.por b c) [ax (.por a b), ax (.por (.pnot a) c)] .none)) = true := by decide
example : (checks seed (.node .instantiation b [ax a] (.substitution [("X", zero), ("X", one)]))) = true := by decide
example : (checks seed (leaf .baseEval base)) = true := by decide

example : (checks seed (.node .instantiation a [ax a] .none)) = true := by decide
example : (!checks seed (.node .instantiation a [ax a] (.substitution [("NIL", x)]))) = true := by
  decide

private def rows : InductionCases := [(.pnot b, [[("X", zero)]])]
private def basis : Formula := .por a (.pnot b)
private def indStep : Formula := .por a (.por (.pnot (.pnot b)) (.pnot b))
private def ordinal : Formula := .pequal (call "ORDP" [x]) (.quote .truth)
private def decrease : Formula :=
  .por (.pnot (.pnot b)) (.pequal (call "ORD<" [zero, x]) (.quote .truth))
private def indCtx : Context :=
  { seed with axioms := [basis, indStep, ordinal, decrease, c] }
private def indAppeal (premises : List Appeal) : Appeal :=
  .node .induction a premises (.induction x rows)

-- Induction checks membership. This order differs from construction order and includes an extra.
example : (checks indCtx (indAppeal ([decrease, c, ordinal, basis, indStep].map ax))) = true := by decide
example : (!checks indCtx (indAppeal ([c, ordinal, basis, indStep].map ax))) = true := by decide
example : (!checks indCtx (indAppeal (leaf (Method.ofName "SKIP") c ::
  [decrease, ordinal, basis, indStep].map ax))) = true := by decide
example : (!checks seed (leaf (Method.ofName "SKIP") a)) = true := by decide
example : (!checks seed (leaf .axiom c)) = true := by decide
example : (!checks seed (.node .theorem c [] (.substitution [("X", x)]))) = true := by decide
example : (!checks seed (.node .cut (.por b c) [ax (.por (.pnot a) c), ax (.por a b)] .none)) = true := by decide
example : (!checks seed (leaf .betaReduction (.pequal (.lambda ["X"] y (.cons zero .nil)) y))) = true := by decide
example : (!checks seed (leaf .functionalEquality
  (.por (.pnot (.pequal x y)) (.por (.pnot (.pequal zero one))
    (.pequal (call "F" [zero, x]) (call "F" [one, y])))))) = true := by decide
example : (!checks { seed with arities := [] } (leaf .baseEval base)) = true := by decide
example : (!checks seed (leaf .baseEval (.pequal (call "+" [zero, x]) x))) = true := by decide
example : baseEval "+" [.nat 1073741823, .nat 1] = none := by decide
example : baseEval "-" [.symbol "A", .nat 1] = some (.nat 0) := by decide
example : baseEval "SYMBOL-<" [.nat 1, .symbol "T"] = some .truth := by decide
example : baseEval "<" [.nil, .nat 1] = some .truth := by decide
example : baseEval "IF" [.nat 0, .truth, .nil] = some .truth := by decide
example : baseEval "EQUAL" [.cons .nil .truth, .cons .nil .truth] = some .truth := by decide
example : baseEval "CONSP" [.cons .nil .truth] = some .truth := by decide
example : baseEval "CONS" [.nil, .truth] = some (.cons .nil .truth) := by decide
example : baseEval "CAR" [.nat 0] = some .nil := by decide
example : baseEval "CDR" [.cons .nil .truth] = some .truth := by decide
example : baseEval "SYMBOLP" [.nil] = some .truth := by decide
example : baseEval "NATP" [.nil] = some .nil := by decide

private def optionalLevel {Input : Type} (lower : Level Input) : Level (Option Input) :=
  ⟨fun ctx input => input >>= lower.check ctx⟩

private def optionalRefines {Input : Type} (lower : Level Input) :
    (optionalLevel lower).Refines lower where
  reduce _ input := input
  preserves := by
    intro ctx input f accepted
    cases input with
    | none => cases accepted
    | some witness => exact ⟨witness, rfl, accepted⟩

example : (optionalLevel (optionalLevel level)).Contract :=
  ((optionalRefines (optionalLevel level)).trans (optionalRefines level)).contract level_contract

-- A concrete compatible model with natural ordinal values and the standard base operations.
private def natModel : Interpretation
  | "ORDP", [n] => Object.bool n.isNat
  | "ORD<", [x, y] => Object.bool (decide (x.natFix < y.natFix))
  | name, values => (baseEval name values).getD .nil

private theorem natModelCompatible : Compatible natModel where
  base := by
    intro name values result h
    unfold natModel
    split
    · contradiction
    · contradiction
    · simp [h]
  ordinal := by
    apply Subrelation.wf (r := fun x y : Object => x.natFix < y.natFix) _ (measure Object.natFix).wf
    intro x y h
    have lt := h.2.2
    by_cases desc : x.natFix < y.natFix
    · exact desc
    · simp [natModel, Object.bool, Object.nil, Object.truth, desc] at lt

example : base.Valid natModel := by
  let ctx : Context := { arities := [("+", 2)] }
  apply check_sound (ctx := ctx) (appeal := leaf .baseEval base) (by unfold Level.Accepts; decide) natModelCompatible
  exact ⟨by simp [ctx], by simp [ctx], by simp [ctx]⟩

#print axioms Level1.step
#print axioms Level1.level
#print axioms Level.Contract
#print axioms Level.Refines.trans
#print axioms Level1.accepts_iff
#print axioms Level1.level_contract
#print axioms Level1.derives_witness
#print axioms Level1.derives_iff_checked
#print axioms Level1.derives_wellFormed
#print axioms Level1.derives_sound
#print axioms Level.Refines.contract
#print axioms Level.Contract.sound
#print axioms Level1.check_sound

end Silmaril.Milawa.Tests
