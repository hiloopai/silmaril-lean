module

public import Silmaril.Logic.Lem.Recursion.Signed.Thms
public import Silmaril.Logic.Lem.Library.Numbers.Powers.Thms

/-! # Mathematical instances of the signed recursive program -/

public section
namespace Silmaril.Logic.Lem.Recursion.Signed
open Library.Numbers

theorem run_equation {α : Type} [Monoid α] (divide : α → α → α) :
    Powers.Equation divide (run 1 (· * ·) divide) :=
  fun b e => congrFun (congrFun (run_eq _ _ _) b) e

/-- HOL4 can choose any inverse at zero. No nonzero-base assumption is made. -/
theorem run_rational (p : Profile) (z : p.choice Rat) :
    run 1 (· * ·) (Rational.divide p z) = Powers.rational p z :=
  (Powers.rational_iff p z _).mp (run_equation _)

theorem run_real : run (1 : ℝ) (· * ·) (· / ·) = (· ^ ·) :=
  (Powers.real_iff _).mp (run_equation _)

end Silmaril.Logic.Lem.Recursion.Signed
