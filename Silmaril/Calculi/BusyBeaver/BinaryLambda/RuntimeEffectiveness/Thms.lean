module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.RuntimeEffectiveness.Defs
public import Mathlib.Computability.RE
public import Cslib.Foundations.Relation.RelatesInSteps
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.RuntimeEffectiveness.Bounded

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda

/-- Bounded halting agrees with the indexed CSLib leftmost reduction relation.
The step index counts β-contractions, including contractions under binders. -/
theorem haltsWithin_iff_exact {word : List Bool} {budget : Nat} :
    HaltsWithin word budget ↔
      ∃ term steps result, decode word = some term ∧ Closed term ∧ steps ≤ budget ∧
        Relation.RelatesInSteps Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.Leftmost
          (toCSLib term) (toCSLib result) steps ∧ BetaNormal result :=
  Proofs.haltsWithin_iff_exact

theorem not_haltsWithin_of_decode_none {word : List Bool} {budget : Nat}
    (h : decode word = none) : ¬ HaltsWithin word budget := by
  simp [HaltsWithin, h]

theorem not_haltsWithin_of_open {word : List Bool} {term : Term} {budget : Nat}
    (h : decode word = some term) (hopen : ¬ Closed term) : ¬ HaltsWithin word budget := by
  simp [HaltsWithin, h, HaltsIn, hopen]

/-- The bounded predicate is primitive recursive on Mathlib's standard
encoding of pairs of bit lists and natural numbers. -/
theorem primrec_haltsWithin : PrimrecPred (fun p : List Bool × Nat => HaltsWithin p.1 p.2) :=
  Proofs.primrec_haltsWithin

/-- Closed-word halting within an exact leftmost β-contraction budget is computable. -/
theorem computable_haltsWithin : ComputablePred (fun p : List Bool × Nat => HaltsWithin p.1 p.2) :=
  primrec_haltsWithin.computablePred

end Silmaril.Calculi.BusyBeaver.BinaryLambda
