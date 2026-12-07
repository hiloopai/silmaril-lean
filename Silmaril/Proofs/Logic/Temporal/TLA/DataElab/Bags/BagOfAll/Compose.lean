module

public import Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll.Compose.Defs

public section

/-! Proofs of the selected-branch evaluation laws of `Bags.BagOfAll.compose`. -/

namespace Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll.ComposeProofs

open Data.Tagged

universe u

variable (policy : Tagged.Policy.{u}) (collection : Tagged.CollectionPolicy.{u})
  (invalid : BagPolicy.{u}) (valuation : Valuation Value.{u})

/-- When every hole is defined, `assignHoles` assigns them all, with the values of `evalHoles`. -/
theorem assignHoles_of_evalHoles : ∀ {holes : List Hole} {assigned : List Nat}
    {witnesses result : Nat → Value.{u}}, holesScoped assigned holes = true →
    evalHoles policy collection invalid valuation witnesses holes = some result →
    assignHoles policy collection invalid valuation witnesses assigned holes =
      (result, (holes.map Hole.slot).reverse ++ assigned)
  | [], _, _, _, _, h => by
    simp only [evalHoles, Option.some.injEq] at h
    simp [assignHoles, h]
  | hole :: rest, assigned, witnesses, result, hs, h => by
    simp only [holesScoped, Bool.and_eq_true] at hs
    obtain ⟨⟨⟨_, hb⟩, hm⟩, hr⟩ := hs
    cases hv : hole.value policy collection invalid valuation witnesses with
    | none => simp [evalHoles, hv] at h
    | some value =>
      simp only [evalHoles, hv, Option.bind_some] at h
      simp only [assignHoles, hb, hm, Bool.and_self, ↓reduceIte, hv]
      rw [assignHoles_of_evalHoles hr h]
      simp

/-- A value of `selectBranch` is the value of the term. -/
theorem selectBranch_sound {witnesses : Nat → Value.{u}} {assigned : List Nat} (term : Expr)
    {value : Value.{u}}
    (h : selectBranch policy collection invalid valuation witnesses assigned term = some value) :
    value = evalExpr policy collection invalid valuation term witnesses := by
  fun_induction selectBranch policy collection invalid valuation witnesses assigned term generalizing value
  case case1 condition yes no ihc ihy ihn =>
    obtain ⟨cv, hc, hb⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := ihc hc
    change value = (open Classical in
      if policy.booleans.IsBoolean (evalExpr policy collection invalid valuation condition witnesses) then
        if policy.booleans.holds (evalExpr policy collection invalid valuation condition witnesses) then
          evalExpr policy collection invalid valuation yes witnesses
        else evalExpr policy collection invalid valuation no witnesses
      else policy.booleans.invalid .conditional [evalExpr policy collection invalid valuation condition witnesses,
        evalExpr policy collection invalid valuation yes witnesses,
        evalExpr policy collection invalid valuation no witnesses])
    split_ifs at hb ⊢
    exacts [ihy hb, ihn hb]
  case case2 h => exact (Option.some.inj h).symm
  case case3 h => exact nomatch h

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
      some (evalExpr policy collection invalid valuation (.ite condition yes no) witnesses) := by
  classical
  have value := selectBranch_sound policy collection invalid valuation condition hc
  change _ = some (if policy.booleans.IsBoolean (evalExpr policy collection invalid valuation condition witnesses)
    then if policy.booleans.holds (evalExpr policy collection invalid valuation condition witnesses) then
      evalExpr policy collection invalid valuation yes witnesses
    else evalExpr policy collection invalid valuation no witnesses
    else policy.booleans.invalid .conditional [evalExpr policy collection invalid valuation condition witnesses,
      evalExpr policy collection invalid valuation yes witnesses,
      evalExpr policy collection invalid valuation no witnesses])
  rw [← value]
  have hb := policy.booleans.isBoolean_ofProp p
  by_cases hp : p
  · have hh := (policy.booleans.holds_ofProp p).mpr hp
    simp only [selectBranch, hc, Option.bind_some, hb, hh, ↓reduceIte, hy]
  · have hh := mt (policy.booleans.holds_ofProp p).mp hp
    simp only [selectBranch, hc, Option.bind_some, hb, hh, ↓reduceIte, hn]

/-- Where both evaluations give a value, they give the same one. -/
theorem evalSelected_eq_of_eval {composite : Composite} {value selected : Value.{u}}
    (h : composite.eval policy collection invalid valuation = some value)
    (hs : composite.evalSelected policy collection invalid valuation = some selected) : selected = value := by
  obtain ⟨witnesses, hw, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Composite.evalSelected, assignHoles_of_evalHoles policy collection invalid valuation
    composite.holesScope hw] at hs
  exact selectBranch_sound policy collection invalid valuation _ hs

end Silmaril.Logic.Temporal.TLA.DataElab.Bags.BagOfAll.ComposeProofs
