module

public import Silmaril.ProofFormats.ProblemRepresentation.Concrete.Thms
public import Silmaril.ProofFormats.ProblemRepresentation.Dasl.Thms
public import Silmaril.ProofFormats.DaslSyntax.FOL.Thms
import all Init.Data.List.SplitOn.Basic -- Expose the splitter for kernel reduction of DIMACS examples.

@[expose] public section

namespace Silmaril.ProofFormats.ProblemRepresentation.Examples

open Silmaril.Logic.SAT (CNF)

def chain : CNF := [[1, -2], [2, -4], [4, -7], [7, -12], [12]]

def chainText : String := "p cnf 12 5\n1 -2 0\n2 -4 0\n4 -7 0\n7 -12 0\n12 0\n"

def chainReflowed : String :=
  "c reverse implications\np cnf 12 5\n1 -2 0 2 -4 0\n4 -7\n0\n7 -12 0\n12 0\n"

theorem chain_decodes : Dimacs.parse? chainText = some chain := by decide +kernel

theorem chain_metrics :
    chainText.utf8ByteSize = 45 ∧ chainReflowed.utf8ByteSize = 68 ∧
    chain.length = 5 ∧ Dimacs.literals chain = 9 ∧
    (Silmaril.Logic.SAT.Dimacs.write chain).length = 14 := by decide +kernel

theorem chain_equiv : Dimacs.per.rel chainText chainReflowed :=
  (checkEquivalent_iff _ _ _).mp (by decide +kernel)

theorem dimacs_rejects :
    (Dimacs.parse? "p cnf 1 1\n1").isNone = true ∧
    (Dimacs.parse? "p cnf 1 1\n2 0").isNone = true ∧
    (Dimacs.parse? "p cnf 1 2\n1 0").isNone = true ∧
    checkEquivalent Dimacs.parse? "p cnf 1 1\n1" "p cnf 1 1\n1" = false := by decide +kernel

theorem dimacs_empty_cases :
    Dimacs.parse? "p cnf 0 0\n" = some [] ∧ Dimacs.parse? "p cnf 0 1\n0\n" = some [[]] :=
  by decide +kernel

/-- Adding a unit clause gives a strict refinement even though both formulas
have models. The all-true assignment distinguishes their model sets. -/
theorem chain_refines : Refines (Dimacs.holds (chain ++ [[-3]])) (Dimacs.holds chain) :=
  Dimacs.append_refines _ _

theorem chain_reverse_fails :
    ¬ Refines (Dimacs.holds chain) (Dimacs.holds (chain ++ [[-3]])) :=
  fun h => Bool.noConfusion (h (fun _ => true) rfl)

theorem chain_both_sat : chain.Sat ∧ (chain ++ [[-3]]).Sat :=
  ⟨⟨fun _ => true, rfl⟩, ⟨fun n => n != 3, rfl⟩⟩

def jobText : String :=
  "(set-logic QF_LRA)\n(declare-const start Real)\n(declare-const finish Real)\n" ++
  "(assert (<= 0 start))\n(assert (<= (+ start 3) finish))\n(assert (<= finish 8))\n(check-sat)\n"

def jobReflowed : String :=
  "; 3-unit job\n(set-logic QF_LRA)\n(declare-const start Real)\n(declare-const finish Real)\n" ++
  "(assert (<= 0 start))\n(assert\n  (<= (+ start 3) finish))\n(assert (<= finish 8))\n(check-sat)\n(exit)\n"

open Silmaril.Logic.Smt (readForms)
open Silmaril.Logic.Smt.Lra.Script (expressionsFuel)

theorem job_metrics :
    jobText.utf8ByteSize = 164 ∧ jobReflowed.utf8ByteSize = 186 ∧
    (readForms jobText.toUTF8.data.toList).map expressionsFuel = some 34 ∧
    (readForms jobReflowed.toUTF8.data.toList).map expressionsFuel = some 36 ∧
    (Smt.parse? jobText).map (·.assertions.length) = some 3 := by decide +kernel

theorem job_equiv : Smt.per.rel jobText jobReflowed :=
  (checkEquivalent_iff _ _ _).mp (by decide +kernel)

theorem smt_rejects :
    (Smt.parse? "(set-logic QF_LRA) (assert (+ 1 2)) (check-sat)").isNone = true ∧
    (Smt.parse? "(set-logic QF_LRA) (check-sat) (check-sat)").isNone = true := by decide +kernel

open Silmaril.Consequence.FirstOrder (orderOps orderRels irrefl)
open Silmaril.ProofFormats.DaslSyntax (inlineAll linkAll)

def orderFormula := DaslSyntax.FOL.formula (DaslSyntax.FOL.Labels.identity orderOps orderRels) 0

theorem fol_placement_equiv :
    (Silmaril.Formats.PER.ofDecoder orderFormula.recover).rel
      (orderFormula.write inlineAll irrefl) (orderFormula.write linkAll irrefl) :=
  Dasl.syntax_per _ _ _ _

end Silmaril.ProofFormats.ProblemRepresentation.Examples
