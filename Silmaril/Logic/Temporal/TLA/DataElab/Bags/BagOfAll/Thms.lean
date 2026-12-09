module

public import Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll.Defs

public section

namespace Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll

open Data.Tagged

universe u

variable (call : CheckedCall) (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (invalid : BagPolicy.{u}) (valuation : Valuation Value.{u})

/-- A bag operand with a finite domain is pushed forward along the actual
applied to each key. `Graph.count_bagOfAll` and the other `Graph.bagOfAll`
laws then describe the result, and `Graph.bagOfAll_reference` ties it to the
pinned `Sum` recursion. -/
theorem CheckedCall.eval_of_bag {g : Graph.{u}}
    (bag : call.evalBag policy collection invalid valuation = .function g) (hg : g.IsBag)
    (hfin : g.domain.Finite) :
    call.eval policy collection invalid valuation =
      some (.function (g.bagOfAll (call.evalMap policy collection invalid valuation))) := by
  rw [CheckedCall.eval, bag, Value.bagOfAll_function hg hfin]

/-- A function operand that is not a bag, or has an infinite domain, is outside the interpretation. -/
theorem CheckedCall.eval_of_not_bag {g : Graph.{u}}
    (bag : call.evalBag policy collection invalid valuation = .function g) (h : ¬ (g.IsBag ∧ g.domain.Finite)) :
    call.eval policy collection invalid valuation = none := by
  rw [CheckedCall.eval, bag, Value.bagOfAll_undefined h]

theorem CheckedCall.eval_of_nonfunction {v : Value.{u}}
    (bag : call.evalBag policy collection invalid valuation = v) (h : v.asFunction = none) :
    call.eval policy collection invalid valuation = none := by
  rw [CheckedCall.eval, bag, Value.bagOfAll_nonfunction h]

end Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll
