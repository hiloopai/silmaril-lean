module

public import Silmaril.Logic.Lem.Indreln.Generation.Schedule.Thms
public import Silmaril.Logic.Lem.Pattern.Defs

/-! # Constructor inverses and earlier relations for rule-local plans -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Generation.Schedule

open Core
variable {F G : Fragment} {n m d : Nat} {σ : Signature n m}
  {T : TypeModel} {δ : TyEnv n} {Γ : Ctx n d} {B : Block F σ} {i : Fin m}

/-- Use the selector only on a successful test. Applied constructor views
include the instantiated operations of a realized datatype group. -/
def unapply [@Pattern.Observations T] {M : @Model T F} {a b : Ty n}
    {make : Pattern.Closed F (.arr b a)} (v : Pattern.View M (.ctor make)) (δ : TyEnv n)
    (x : Val δ a) : Option (Val δ b) :=
  let u : Term F (fun _ : Fin 1 => a) a := .var 0
  if (show Bool from (v.test u).eval M δ (fun _ => x)) then some ((v.select u).eval M δ (fun _ => x)) else none

/-- Compose nested inversions with `Function.IsPartialInv.comp`. -/
theorem unapply_inv [@Pattern.Observations T] {M : @Model T F} {a b : Ty n}
    {make : Pattern.Closed F (.arr b a)} (v : Pattern.View M (.ctor make)) (δ : TyEnv n) :
    Function.IsPartialInv (make.value M δ) (unapply v δ) := by
  intro y x
  have h := v.law (Γ := fun _ : Fin 1 => a) δ (fun _ => x) (.var 0) y
  simp [unapply]; exact h.symm.trans (eq_comm (a := x))

theorem given_value {q : Inputs T σ δ i} {xs} {j} {x} (hf : Fits q xs) (hj : q j = some x) :
    x = xs j := by
  have h := congrFun hf j
  change (q j).getD (xs j) = xs j at h
  rw [hj] at h; exact h

/-- Recover a field from a supplied tuple position. This works on head
inputs and on full tuples returned for child premises. -/
theorem invert_input {q : Inputs T σ δ i} {xs} {j} {x} {α : Type}
    {make : α → Val δ ((σ i).types j)} {get : Val δ ((σ i).types j) → Option α} {y}
    (inv : Function.IsPartialInv make get) (hf : Fits q xs) (hj : q j = some x)
    (e : xs j = make y) : get x = some y :=
  (inv y x).mpr ((given_value hf hj).trans e).symm

/-- Earlier facts obtained from a successful search agree exactly with
the earlier predicate used as a guard in a later environment. -/
theorem invoke_iff (M : Model F) (eqs : EqualArgs T σ δ) {plan : Planner T δ B}
    (complete : Complete M plan) (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    (f : Hom (F.sum (declarations σ)) G) (N : @Model T G) (env : N.reduct f = Compile.extend B M)
    (a : Atom F σ Γ) (ρ : Env δ Γ) {fuel q ws} (h : runWith M eqs plan fuel a.rel q = .ok ws) :
    (a.fact M δ ρ).2 ∈ ws.map (conclusion M) ↔
      ((Compile.invoke a).map f).eval N δ ρ = true ∧ Fits q (a.fact M δ ρ).2 := by
  rw [Term.eval_map, env, Compile.eval_invoke]
  exact conclusionsWith_iff M eqs complete hc h _

end Silmaril.Logic.Lem.Indreln.Generation.Schedule
