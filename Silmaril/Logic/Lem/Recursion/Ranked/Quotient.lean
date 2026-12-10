module

public import Silmaril.Logic.Lem.Recursion.Ranked.Thms

/-! # Rank by a quotient in any representation of the input -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Ranked.Arms
open Core
variable {n : Nat} {F : Fragment} {a c b : Ty n} {I : TypeModel}
  (e : Arms F a c b) (M : Model F) (δ : TyEnv n)

/-- Neither injectivity of the rank nor a bound on the accumulator
is needed. The divisor may depend on the current input. -/
def quotientRank (size divisor : Val δ a → Nat)
    (zero : ∀ x, size x = 0 → e.stops M δ x = true)
    (large : ∀ x, e.stops M δ x = false → 1 < divisor x)
    (divides : ∀ x, e.stops M δ x = false → size (e.key M δ x) = size x / divisor x) : e.Rank M δ :=
  ⟨size, fun x call => by
    rw [divides x call]
    exact Nat.div_lt_self (Nat.pos_of_ne_zero (fun z => Bool.false_ne_true (call.symm.trans (zero x z))))
      (large x call)⟩

end Silmaril.Logic.Lem.Recursion.Ranked.Arms
