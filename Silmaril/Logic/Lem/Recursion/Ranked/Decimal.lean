module

public import Silmaril.Logic.Lem.Recursion.Ranked.Quotient
public import Silmaril.Logic.Lem.Library.Strings.Thms
import Silmaril.Proofs.Logic.Lem.Recursion.Ranked.Decimal

/-! # Decimal accumulator equations on represented carriers -/

public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Arms
open Core Library.Strings
variable {n : Nat} {F : Fragment} {a c b : Ty n} {I : TypeModel}

/-- Four local laws suffice at the chosen interpretation. Combined with
`Library.Strings.digits_eq`, the result at positive input is the HOL4
decimal expansion followed by the original suffix. At zero it is the suffix. -/
theorem decimal (e : Arms F a c b) (M : Model F) (δ : TyEnv n)
    (size : Val δ a → Nat) (acc : Val δ c → List UInt8) (out : Val δ b → List UInt8)
    (stop : ∀ x, e.stops M δ x = true ↔ size x = 0)
    (base : ∀ x y, size x = 0 → out (e.answer M δ x y) = acc y)
    (div : ∀ x, size x ≠ 0 → size (e.key M δ x) = size x / 10)
    (push : ∀ x y, size x ≠ 0 → acc (e.accum M δ x y) = digit (size x) :: acc y)
    {f : Val δ a → Val δ c → Val δ b} (eq : e.Equation M δ f) (x : Val δ a) (y : Val δ c) :
    out (f x y) = digits (size x) (acc y) :=
  Proofs.decimal e M δ size acc out stop base div push eq x y

end Silmaril.Logic.Lem.Recursion.Ranked.Arms
