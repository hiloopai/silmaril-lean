module

public import Silmaril.Logic.Lem.Datatype.Operators.Thms

/-! # Curried functions and Core methods in constructor coordinates -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype

open Core
variable {D : TypeModel} {n k : Nat} (δ : TyEnv n) (a : Fin k → Ty n) (r : Ty n)

theorem curry_uncurry (f : Val δ (Ty.arrows a r)) :
    Curried.curry δ a r (Curried.uncurry δ a r f) = f := by
  induction k with
  | zero => rfl
  | succ k ih => exact funext (fun x => ih (fun j => a j.succ) (f x))

/-- Includes nullary functions and preserves the distinction between a
single product argument and two curried arguments. -/
def uncurried : Val δ (Ty.arrows a r) ≃ (Curried.Args δ a → Val δ r) :=
  ⟨Curried.uncurry δ a r, Curried.curry δ a r, curry_uncurry δ a r,
    fun f => funext (Curried.uncurry_curry δ a r f)⟩

variable {K : Type} [DecidableEq K] {arity : K → Nat} (ts : (c : K) → Fin (arity c) → Ty n)

/-- Interpret all seven methods from one disjoint, exhaustive decomposition.
A selector on the wrong tag returns the chosen field points. -/
def Method.fromOut (m : Val δ r ≃ Σ c, Curried.Args δ (ts c)) (c : K) {b}
    (o : Method r (ts c) b) : Val δ b :=
  o.eval δ (fun xs => m.symm ⟨c, xs⟩) (fun x => decide ((m x).1 = c)) fun x =>
    let p := m x
    if hit : p.1 = c then hit ▸ p.2 else fun j => ((ts c j).denote δ).point

end Silmaril.Logic.Lem.Datatype
