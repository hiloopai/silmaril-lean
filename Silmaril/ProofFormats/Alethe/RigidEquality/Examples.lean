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

open Lean in
run_cmd do
  for theoremName in [``checkTrans_sound, ``finish_unsat, ``p4Unsat] do
    let axioms ← collectAxioms theoremName
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected rigid equality axioms for {theoremName}: {axioms}"

end Silmaril.ProofFormats.Alethe.RigidEquality.Examples
