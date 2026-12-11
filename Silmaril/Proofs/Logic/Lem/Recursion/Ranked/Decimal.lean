module

public import Silmaril.Logic.Lem.Recursion.Ranked.Quotient
public import Silmaril.Logic.Lem.Library.Strings.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Proofs
open Core Library.Strings
variable {n : Nat} {F : Fragment} {a c b : Ty n} {I : TypeModel}

theorem decimal (e : Arms F a c b) (M : Model F) (δ : TyEnv n)
    (size : Val δ a → Nat) (acc : Val δ c → List UInt8) (out : Val δ b → List UInt8)
    (stop : ∀ x, e.stops M δ x = true ↔ size x = 0)
    (base : ∀ x y, size x = 0 → out (e.answer M δ x y) = acc y)
    (div : ∀ x, size x ≠ 0 → size (e.key M δ x) = size x / 10)
    (push : ∀ x y, size x ≠ 0 → acc (e.accum M δ x y) = digit (size x) :: acc y)
    {f : Val δ a → Val δ c → Val δ b} (eq : e.Equation M δ f) (x : Val δ a) (y : Val δ c) :
    out (f x y) = digits (size x) (acc y) := by
  induction x using (measure size).wf.induction generalizing y with
  | h x ih =>
    rw [eq x y, digits]
    by_cases hz : size x = 0
    · rw [ite_eq_left ((stop x).mpr hz), ite_eq_left hz]
      exact base x y hz
    · have lt : size (e.key M δ x) < size x := by rw [div x hz]; omega
      rw [ite_eq_right (mt (stop x).mp hz), ite_eq_right hz, ih _ lt, div x hz, push x y hz]

end Silmaril.Logic.Lem.Recursion.Ranked.Proofs
