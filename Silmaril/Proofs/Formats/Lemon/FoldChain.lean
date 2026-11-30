module
public import Silmaril.Formats.Lemon.Table.Fold.Defs

namespace Silmaril.Proofs.Formats.Lemon

open Silmaril.Formats.Lemon.Table

public theorem foldChain_of_check {production : RuleId → Option Production} {rhs : String}
    {steps : List FoldStep} (h : checkFoldChain production rhs steps = true) :
    FoldChain production rhs steps := by
  induction steps generalizing rhs with
  | nil => exact .nil _
  | cons step tail ih =>
    cases found : production step.rule with
    | none => simp [checkFoldChain, found] at h
    | some prod =>
      simp only [checkFoldChain, found, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .cons found h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 (ih h.2)

end Silmaril.Proofs.Formats.Lemon
