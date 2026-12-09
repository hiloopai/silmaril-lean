module

public import Silmaril.ProofFormats.Alethe.RigidEquality.Defs
public import Silmaril.Logic.Consequence.Resolution.RigidEquality.Thms
import all Silmaril.Logic.Consequence.Resolution.Defs
import all Silmaril.Logic.Consequence.Resolution.RigidEquality.Defs
import Lean
meta import Silmaril.ProofFormats.Alethe.RigidEquality.Defs
meta import Lean

/-! Checked replay of the pinned cvc5 symmetry trace and rigid rule regressions. -/

namespace Silmaril.ProofFormats.Alethe.RigidEquality.Examples

open Silmaril.Consequence (Line)
open Silmaril.Consequence.Resolution (Clause neg)
open Silmaril.Consequence.Resolution.RigidEquality
open Silmaril.Logic.Smt (SE readForms)

meta section
open Lean
deriving instance ToExpr for SE
deriving instance ToExpr for Silmaril.Consequence.Resolution.Rule
deriving instance ToExpr for Silmaril.Consequence.Resolution.RigidEquality.Rule
deriving instance ToExpr for Line
end

@[expose] public def declarations : Declarations := [("a", "U"), ("b", "U")]
@[expose] public def assertions : List SE := [eq "a" "b", neg (eq "b" "a")]

private def certificate : String := include_str "../../../../tests/alethe/cvc5-1.4.2/p4.alethe"

public def lines : List (Line Rule Clause) := by_elab do
  let result := RigidEquality.readProof assertions certificate.toUTF8.toList
  return Lean.toExpr (← Lean.ofExcept (result.mapError reprStr))

public theorem checked : (checker declarations).check assertions lines = true := by rfl

/-- The pinned cvc5 trace refutes the fixed-signature equality problem. -/
public theorem p4Unsat : Consequence.Refutation.Unsat (Holds (decls := declarations)) assertions :=
  (checker declarations).sound checked

#guard
  let smt := include_str "../../../../tests/alethe/cvc5-1.4.2/p4.smt2"
  readForms smt.toUTF8.toList == some
    ([.list [.atom "set-logic", .atom "QF_UF"], .list [.atom "declare-sort", .atom "U", .atom "0"]] ++
      declarations.map (fun (name, sort) => .list [.atom "declare-const", .atom name, .atom sort]) ++
      assertions.map (fun φ => .list [.atom "assert", φ]) ++ [.list [.atom "check-sat"]])

private def replay (trace : String) :=
  RigidEquality.checkAssertions declarations assertions trace.toUTF8.toList

#guard (replay certificate).isOk
#guard !(replay "unsat").isOk
#guard !(replay (certificate.replace "(cl (not @p_1))" "(cl @p_1)")).isOk
#guard !(replay (certificate.replace ":premises (a1)" ":premises (a1 a0)")).isOk
#guard !(replay (certificate.replace ":rule not_symm" ":rule not_symm :args (a)")).isOk
#guard !(replay (certificate.replace ":rule not_symm" ":rule not_symm :args () :args (a)")).isOk
#guard !checkNotSymm declarations
  [[neg (.list [.atom "=", .list [.atom "f", .atom "b"], .atom "a"])]]
  [neg (.list [.atom "=", .atom "a", .list [.atom "f", .atom "b"]])]
#guard !checkNotSymm [("a", "U"), ("b", "V")] [[neg (eq "b" "a")]] [neg (eq "a" "b")]
#guard !checkNotSymm [("a", "U")] [[neg (eq "b" "a")]] [neg (eq "a" "b")]

private def transDecls : Declarations := [("a", "U"), ("b", "U"), ("c", "U"), ("d", "U")]
private def transPremises : List Clause := [[eq "a" "b"], [eq "b" "c"]]

#guard checkTrans transDecls transPremises [eq "a" "c"]
#guard !checkTrans transDecls transPremises.reverse [eq "a" "c"]
#guard !checkTrans transDecls [[eq "a" "b"], [eq "c" "b"]] [eq "a" "c"]
#guard !checkTrans transDecls [[eq "a" "b"], [eq "d" "c"]] [eq "a" "c"]
#guard !checkTrans transDecls [[eq "a" "b", eq "a" "d"], [eq "b" "c"]] [eq "a" "c"]
#guard !checkTrans transDecls (transPremises ++ [[eq "c" "d"]]) [eq "a" "d"]
#guard !checkTrans transDecls transPremises [eq "c" "a"]
#guard !checkTrans transDecls transPremises [eq "a" "c", eq "a" "d"]
#guard !checkTrans [("a", "U"), ("b", "V"), ("c", "U")] transPremises [eq "a" "c"]
#guard !checkTrans [("a", "U"), ("b", "U")] transPremises [eq "a" "c"]

-- Boolean transitivity: no operand may be a declared constant.
private def p : SE := .list [.atom "not", eq "a" "b"]
private def q : SE := .list [.atom "not", eq "b" "c"]
private def r : SE := .atom "false"
private def tt : SE := .atom "true"

#guard checkTrans transDecls [[equal p q], [equal q r]] [equal p r]
#guard !checkTrans transDecls [[equal p q], [equal q r]] [equal r p]
#guard !checkTrans transDecls [[equal p (.atom "a")], [equal (.atom "a") r]] [equal p r]
#guard !checkTrans transDecls [[equal (.atom "a") q], [equal q (.atom "b")]] [equal (.atom "a") (.atom "b")]
#guard !checkTrans transDecls [[equal p q], [equal p r]] [equal p r]

-- Reflexivity of any term, and no premises.
#guard checkRefl [] [eq "a" "a"]
#guard checkRefl [] [equal p p]
#guard !checkRefl [] [eq "a" "b"]
#guard !checkRefl [[eq "a" "b"]] [eq "a" "a"]

-- Congruence: one premise per argument, in order, under a symbol with a fixed meaning.
#guard checkCong transDecls [[eq "a" "c"], [eq "b" "b"]] [equal (eq "a" "b") (eq "c" "b")]
#guard checkCong transDecls [[equal p q]] [equal (neg p) (neg q)]
#guard checkCong transDecls [[equal p q], [equal r r]]
  [equal (.list [.atom "and", p, r]) (.list [.atom "and", q, r])]
#guard checkCong transDecls [[equal p q], [equal r tt]]
  [equal (.list [.atom "or", p, r]) (.list [.atom "or", q, tt])]
#guard checkCong transDecls [[equal p q], [equal r r]] [equal (equal p r) (equal q r)]
#guard !checkCong transDecls [[eq "b" "b"], [eq "a" "c"]] [equal (eq "a" "b") (eq "c" "b")]
#guard !checkCong transDecls [[eq "a" "c"]] [equal (eq "a" "b") (eq "c" "b")]
#guard !checkCong transDecls [[eq "a" "c"], [eq "b" "b"], [eq "b" "b"]] [equal (eq "a" "b") (eq "c" "b")]
#guard !checkCong [("a", "U"), ("b", "U"), ("c", "V")] [[eq "a" "c"], [eq "b" "b"]]
  [equal (eq "a" "b") (eq "c" "b")]
#guard !checkCong transDecls [[equal p q]] [equal (neg p) (.list [.atom "and", q])]
#guard !checkCong transDecls [[eq "a" "b"]] [equal (neg (.atom "a")) (neg (.atom "b"))]
#guard !checkCong transDecls [[eq "a" "b"]] [equal (.list [.atom "f", .atom "a"]) (.list [.atom "f", .atom "b"])]
#guard !checkCong transDecls [[equal p (.atom "a")], [equal r r]] [equal (equal p r) (equal (.atom "a") r)]

-- The equivalence tautologies over Boolean operands only.
#guard checkEquivPos2 transDecls [] [neg (equal p r), neg p, r]
#guard checkEquivPos1 transDecls [] [neg (equal p r), p, neg r]
#guard !checkEquivPos2 transDecls [] [neg (equal p r), p, r]
#guard !checkEquivPos2 transDecls [] [neg (equal p r), neg r, p]
#guard !checkEquivPos2 transDecls [[p]] [neg (equal p r), neg p, r]
#guard !checkEquivPos2 transDecls [] [neg (eq "a" "b"), neg (.atom "a"), .atom "b"]
#guard !checkEquivPos1 transDecls [] [neg (eq "a" "b"), .atom "a", neg (.atom "b")]

-- The RARE rewrite eq-refl, only when `true` is not a declared constant.
#guard checkRewrite transDecls "eq-refl" [.atom "a"] [] [equal (eq "a" "a") tt]
#guard checkRewrite transDecls "eq-refl" [p] [] [equal (equal p p) tt]
#guard !checkRewrite transDecls "eq-refl" [.atom "b"] [] [equal (eq "a" "a") tt]
#guard !checkRewrite transDecls "eq-refl" [.atom "a"] [] [equal (eq "a" "a") r]
#guard !checkRewrite transDecls "eq-refl" [.atom "a"] [[eq "a" "a"]] [equal (eq "a" "a") tt]
#guard !checkRewrite transDecls "eq-symm" [.atom "a"] [] [equal (eq "a" "a") tt]
#guard !checkRewrite (("true", "U") :: transDecls) "eq-refl" [.atom "a"] [] [equal (eq "a" "a") tt]

-- Evaluation of closed Boolean terms.
#guard checkEvaluate transDecls [] [equal (neg tt) r]
#guard checkEvaluate transDecls [] [equal (.list [.atom "or", r, neg r]) tt]
#guard checkEvaluate transDecls [] [equal (.list [.atom "and"]) tt]
#guard !checkEvaluate transDecls [] [equal (neg tt) tt]
#guard !checkEvaluate transDecls [] [equal (neg p) r]
#guard !checkEvaluate transDecls [] [equal (eq "a" "a") tt]
#guard !checkEvaluate (("false", "U") :: transDecls) [] [equal (neg tt) r]

open Lean in
run_cmd do
  for theoremName in [``checkTrans_sound, ``locallySound, ``holds_iff_eval, ``finish_unsat, ``p4Unsat] do
    let axioms ← collectAxioms theoremName
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected rigid equality axioms for {theoremName}: {axioms}"

end Silmaril.ProofFormats.Alethe.RigidEquality.Examples
