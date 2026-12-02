module

public import Silmaril.Logic.Milawa.Level8.EqTrace.Defs
import Silmaril.Proofs.Logic.Milawa.Level8.EqTrace.Validation

public section

namespace Silmaril.Milawa.Level8.EqTrace

theorem term_less_asymm {a b : Term} (order : termLess a b = true) :
    termLess b a = false :=
  Proofs.term_less_asymm order

theorem ordered_of_guard {ctx : Context} {box : Hypbox} {tree : Tree}
    (guard : sourceGuard ctx box tree = true) : termLess tree.ends.lhs tree.ends.rhs = true :=
  Proofs.ordered_of_guard guard

theorem negative_term {term : Term} {encoded : NegativeEncoding × Term}
    (h : negative? term = some encoded) : encoded.1.term encoded.2 = term :=
  Proofs.negative_term h

theorem ordered_hypothesis_spec {method : Method} {ends : Endpoints}
    {box : Hypbox} {choice : OrderedHypothesis}
    (h : selectHypothesis method ends box = some choice) :
    choice.box = box ∧ choice.leaf.ends = ends :=
  Proofs.ordered_hypothesis_spec h

theorem OrderedHypothesis.formula_eq (choice : OrderedHypothesis) :
    choice.box.formula = some choice.common :=
  Proofs.ordered_hypothesis_formula choice

theorem Transitivity.guard_spec {method : Transitivity} {ends first second : Endpoints}
    (h : method.guard ends first second = true) :
    let chain := method.chain first second
    ends.lhs = chain.1.lhs ∧ chain.1.rhs = chain.2.lhs ∧ ends.rhs = chain.2.rhs ∧
      (ends.iffp || !first.iffp) = true ∧ (ends.iffp || !second.iffp) = true :=
  Proofs.transitivity_guard_spec h

end Silmaril.Milawa.Level8.EqTrace
