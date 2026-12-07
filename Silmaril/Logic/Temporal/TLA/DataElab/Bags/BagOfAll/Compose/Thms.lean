module

public import Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll.Compose.Defs
import Silmaril.Proofs.Logic.Temporal.TLA.DataElab.Bags.BagOfAll.Compose

public section

/-! Evaluation laws for `compose`, uniform over every admitted expression.

A hole whose operand is a bag with a finite domain has the pushed-forward
graph as its value, so `Graph.count_bagOfAll` and the other `Graph.bagOfAll`
laws describe it, and `Graph.bagOfAll_reference` ties it to the pinned `Sum`
recursion. The enclosing expression is then evaluated with that value in the
hole's slot. A hole outside the guarded domain makes the whole value `none`.

`Composite.evalSelected` agrees with `Composite.eval` wherever both give a
value. The step laws below evaluate it: holes are assigned or skipped in
order, and an `.ite` of the result selects its branch by its condition. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll

open Data.Tagged

universe u

variable (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (invalid : BagPolicy.{u}) (valuation : Valuation Value.{u})

theorem Hole.value_of_bag {hole : Hole} {witnesses : Nat → Value.{u}} {g : Graph.{u}}
    (bag : evalExpr policy collection invalid valuation hole.bag witnesses = .function g)
    (hg : g.IsBag) (hfin : g.domain.Finite) :
    hole.value policy collection invalid valuation witnesses =
      some (.function (g.bagOfAll fun key =>
        evalExpr policy collection invalid valuation hole.map (withWitness witnesses hole.slot key))) := by
  rw [Hole.value, bag, Value.bagOfAll_function hg hfin]

theorem Hole.value_of_not_bag {hole : Hole} {witnesses : Nat → Value.{u}} {g : Graph.{u}}
    (bag : evalExpr policy collection invalid valuation hole.bag witnesses = .function g)
    (h : ¬ (g.IsBag ∧ g.domain.Finite)) :
    hole.value policy collection invalid valuation witnesses = none := by
  rw [Hole.value, bag, Value.bagOfAll_undefined h]

theorem Hole.value_of_nonfunction {hole : Hole} {witnesses : Nat → Value.{u}} {v : Value.{u}}
    (bag : evalExpr policy collection invalid valuation hole.bag witnesses = v) (h : v.asFunction = none) :
    hole.value policy collection invalid valuation witnesses = none := by
  rw [Hole.value, bag, Value.bagOfAll_nonfunction h]

theorem evalHoles_cons_of_value {hole : Hole} {rest : List Hole} {witnesses : Nat → Value.{u}}
    {value : Value.{u}} (h : hole.value policy collection invalid valuation witnesses = some value) :
    evalHoles policy collection invalid valuation witnesses (hole :: rest) =
      evalHoles policy collection invalid valuation (withWitness witnesses hole.slot value) rest := by
  simp [evalHoles, h]

theorem evalHoles_cons_of_none {hole : Hole} {rest : List Hole} {witnesses : Nat → Value.{u}}
    (h : hole.value policy collection invalid valuation witnesses = none) :
    evalHoles policy collection invalid valuation witnesses (hole :: rest) = none := by
  simp [evalHoles, h]

/-- With every hole defined, the expression is evaluated with their values. -/
theorem Composite.eval_of_evalHoles {composite : Composite} {witnesses : Nat → Value.{u}}
    (h : evalHoles policy collection invalid valuation (fun _ => .set .empty) composite.holes =
      some witnesses) :
    composite.eval policy collection invalid valuation =
      some (evalExpr policy collection invalid valuation composite.result witnesses) := by
  rw [Composite.eval, h, Option.map_some]

theorem Composite.eval_of_evalHoles_none {composite : Composite}
    (h : evalHoles policy collection invalid valuation (fun _ => .set .empty) composite.holes = none) :
    composite.eval policy collection invalid valuation = none := by
  rw [Composite.eval, h, Option.map_none]

/-- Without a `BagOfAll` call, the expression is evaluated as `Checked.lowerState` lowers it. -/
theorem Composite.eval_of_nil {composite : Composite} (h : composite.holes = []) :
    composite.eval policy collection invalid valuation =
      some (evalExpr policy collection invalid valuation composite.result fun _ => .set .empty) :=
  composite.eval_of_evalHoles policy collection invalid valuation (by rw [h]; rfl)

/-! ### Selected-branch evaluation -/

theorem assignHoles_nil {witnesses : Nat → Value.{u}} {assigned : List Nat} :
    assignHoles policy collection invalid valuation witnesses assigned [] = (witnesses, assigned) := rfl

theorem assignHoles_cons_of_value {hole : Hole} {rest : List Hole} {witnesses : Nat → Value.{u}}
    {assigned : List Nat} {value : Value.{u}} (bag : hole.bag.isWellFormed assigned = true)
    (map : hole.map.isWellFormed (hole.slot :: assigned) = true)
    (h : hole.value policy collection invalid valuation witnesses = some value) :
    assignHoles policy collection invalid valuation witnesses assigned (hole :: rest) =
      assignHoles policy collection invalid valuation (withWitness witnesses hole.slot value)
        (hole.slot :: assigned) rest := by
  simp [assignHoles, bag, map, h]

theorem assignHoles_cons_of_none {hole : Hole} {rest : List Hole} {witnesses : Nat → Value.{u}}
    {assigned : List Nat} (h : hole.value policy collection invalid valuation witnesses = none) :
    assignHoles policy collection invalid valuation witnesses assigned (hole :: rest) =
      assignHoles policy collection invalid valuation witnesses assigned rest := by
  simp only [assignHoles, h]; split <;> rfl

/-- With every hole defined, `assignHoles` assigns the values of `evalHoles`
to all hole slots. -/
theorem assignHoles_of_evalHoles {holes : List Hole} {assigned : List Nat}
    {witnesses result : Nat → Value.{u}} (scope : holesScoped assigned holes = true)
    (h : evalHoles policy collection invalid valuation witnesses holes = some result) :
    assignHoles policy collection invalid valuation witnesses assigned holes =
      (result, (holes.map Hole.slot).reverse ++ assigned) :=
  ComposeProofs.assignHoles_of_evalHoles policy collection invalid valuation scope h

open Classical in
theorem selectBranch_ite_ofProp {witnesses : Nat → Value.{u}} {assigned : List Nat}
    {condition yes no : Expr} {p : Prop}
    (h : selectBranch policy collection invalid valuation witnesses assigned condition =
      some (policy.booleans.ofProp p)) :
    selectBranch policy collection invalid valuation witnesses assigned (.ite condition yes no) =
      if p then selectBranch policy collection invalid valuation witnesses assigned yes
      else selectBranch policy collection invalid valuation witnesses assigned no := by
  simp [selectBranch, h, policy.booleans.isBoolean_ofProp, policy.booleans.holds_ofProp]

theorem selectBranch_ite_of_not_boolean {witnesses : Nat → Value.{u}} {assigned : List Nat}
    {condition yes no : Expr} {value : Value.{u}}
    (h : selectBranch policy collection invalid valuation witnesses assigned condition = some value)
    (hb : ¬ policy.booleans.IsBoolean value) :
    selectBranch policy collection invalid valuation witnesses assigned (.ite condition yes no) = none := by
  simp [selectBranch, h, hb]

theorem selectBranch_ite_of_none {witnesses : Nat → Value.{u}} {assigned : List Nat}
    {condition yes no : Expr}
    (h : selectBranch policy collection invalid valuation witnesses assigned condition = none) :
    selectBranch policy collection invalid valuation witnesses assigned (.ite condition yes no) = none := by
  simp [selectBranch, h]

/-- A term other than `.ite` that reads only assigned slots has its value. -/
theorem selectBranch_of_wellFormed {witnesses : Nat → Value.{u}} {assigned : List Nat} {term : Expr}
    (shape : ∀ condition yes no, term ≠ .ite condition yes no) (h : term.isWellFormed assigned = true) :
    selectBranch policy collection invalid valuation witnesses assigned term =
      some (evalExpr policy collection invalid valuation term witnesses) := by
  rw [selectBranch.eq_2 _ _ _ _ _ _ _ shape, ite_eq_left h]

theorem selectBranch_of_not_wellFormed {witnesses : Nat → Value.{u}} {assigned : List Nat} {term : Expr}
    (shape : ∀ condition yes no, term ≠ .ite condition yes no) (h : term.isWellFormed assigned = false) :
    selectBranch policy collection invalid valuation witnesses assigned term = none := by
  rw [selectBranch.eq_2 _ _ _ _ _ _ _ shape, ite_eq_right (by simp [h])]

/-- Every value of `selectBranch` is the value of the term. -/
theorem selectBranch_sound {witnesses : Nat → Value.{u}} {assigned : List Nat} {term : Expr}
    {value : Value.{u}}
    (h : selectBranch policy collection invalid valuation witnesses assigned term = some value) :
    value = evalExpr policy collection invalid valuation term witnesses :=
  ComposeProofs.selectBranch_sound policy collection invalid valuation term h

/-- An `.ite` whose condition is a Boolean and whose branches both have their
values under `selectBranch` has its value. -/
theorem selectBranch_ite_eval {witnesses : Nat → Value.{u}} {assigned : List Nat}
    {condition yes no : Expr} {p : Prop}
    (hc : selectBranch policy collection invalid valuation witnesses assigned condition =
      some (policy.booleans.ofProp p))
    (hy : selectBranch policy collection invalid valuation witnesses assigned yes =
      some (evalExpr policy collection invalid valuation yes witnesses))
    (hn : selectBranch policy collection invalid valuation witnesses assigned no =
      some (evalExpr policy collection invalid valuation no witnesses)) :
    selectBranch policy collection invalid valuation witnesses assigned (.ite condition yes no) =
      some (evalExpr policy collection invalid valuation (.ite condition yes no) witnesses) :=
  ComposeProofs.selectBranch_ite_eval policy collection invalid valuation hc hy hn

theorem Composite.evalSelected_of_assignHoles {composite : Composite} {witnesses : Nat → Value.{u}}
    {assigned : List Nat}
    (h : assignHoles policy collection invalid valuation (fun _ => .set .empty) [] composite.holes =
      (witnesses, assigned)) :
    composite.evalSelected policy collection invalid valuation =
      selectBranch policy collection invalid valuation witnesses assigned composite.result := by
  rw [Composite.evalSelected, h]

/-- Agreement: where `eval` and `evalSelected` both give a value, it is the same. -/
theorem Composite.evalSelected_eq_of_eval {composite : Composite} {value selected : Value.{u}}
    (h : composite.eval policy collection invalid valuation = some value)
    (hs : composite.evalSelected policy collection invalid valuation = some selected) : selected = value :=
  ComposeProofs.evalSelected_eq_of_eval policy collection invalid valuation h hs

end Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll
