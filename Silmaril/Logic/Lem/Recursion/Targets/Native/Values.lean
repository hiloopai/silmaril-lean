module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.Unfolding
public import Silmaril.Logic.Lem.Recursion.Ranked.Decimal

import Silmaril.Proofs.Logic.Lem.Recursion.Targets.Native.Values

/-! # Reading unique solutions on different carriers -/

public section
namespace Silmaril.Logic.Lem.Recursion.Native
open Core Library.Strings
variable {F : Fragment} {D : TypeModel} {M : Model F}

/-- A representation for the base that preserves the three operations suffices. -/
theorem signed {a i : Ty 0} {h : @Signed.V D i = Int}
    {p : Signed.Program F a} {u : Signed.Body F a i} (ok : p.Validates M h u)
    {α : Type} (view : @Signed.V D a ≃ α) (z : α) (mul div : α → α → α)
    (initial : view (p.initial.value M Fin.elim0) = z)
    (pos : ∀ x y, view (p.mul.value M Fin.elim0 x y) = mul (view x) (view y))
    (neg : ∀ x y, view (p.div.value M Fin.elim0 x y) = div (view x) (view y)) :
    Determines (.lam u) M Fin.elim0 (fun b e => view.symm (Signed.run z mul div (view b) (cast h e))) :=
  Proofs.signed ok view z mul div initial pos neg

/-- No inverse is needed for the input and accumulator representations.
The four scalar laws imply termination. -/
theorem decimal {n : Nat} {a c b : Ty n} (e : Ranked.Arms F a c b)
    {data : Hom Data.fragment F} (std : M.reduct data = Data.model) (δ : TyEnv n)
    (size : Val δ a → Nat) (acc : Val δ c → List UInt8) (out : Val δ b ≃ List UInt8)
    (stop : ∀ x, e.stops M δ x = true ↔ size x = 0)
    (base : ∀ x y, size x = 0 → out (e.answer M δ x y) = acc y)
    (div : ∀ x, size x ≠ 0 → size (e.key M δ x) = size x / 10)
    (push : ∀ x y, size x ≠ 0 → acc (e.accum M δ x y) = digit (size x) :: acc y) :
    Determines (e.operator data) M δ (fun x y => out.symm (digits (size x) (acc y))) :=
  Proofs.decimal e std δ size acc out stop base div push

end Silmaril.Logic.Lem.Recursion.Native
