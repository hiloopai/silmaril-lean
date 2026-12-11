module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.Values
public import Silmaril.Logic.Lem.Recursion.Signed.Examples

/-! # Independent implementations of the named powers -/

public section
namespace Silmaril.Logic.Lem.Recursion.Native
open Core Library.Numbers
variable {F : Fragment} {D : TypeModel} {M : Model F} {a i : Ty 0}
  {h : @Signed.V D i = Int} {p : Signed.Program F a} {u : Signed.Body F a i}
  (ok : p.Validates M h u)

section Rational
variable (view : @Signed.V D a ≃ Rat)
  (one : view (p.initial.value M Fin.elim0) = 1)
  (mul : ∀ x y, view (p.mul.value M Fin.elim0 x y) = view x * view y)

include ok one mul

/-- The inverse of zero remains a parameter of the HOL4 source model. -/
theorem rational_hol (z : Rat)
    (div : ∀ x y, view (p.div.value M Fin.elim0 x y) = Rational.divide Lem.Standard.holNumbers z (view x) (view y)) :
    ∃ f, Signed.Examples.rational false z = some f ∧
      Determines (.lam u) M Fin.elim0 (fun b e => view.symm (f (view b) (cast h e))) :=
  ⟨_, Signed.Examples.rational_hol z, Signed.run_rational _ _ ▸ signed ok view 1 (· * ·) _ one mul div⟩

theorem rational_isabelle
    (div : ∀ x y, view (p.div.value M Fin.elim0 x y) = Rational.divide .isabelle () (view x) (view y)) :
    ∃ f, Signed.Examples.rational true 0 = some f ∧
      Determines (.lam u) M Fin.elim0 (fun b e => view.symm (f (view b) (cast h e))) :=
  ⟨_, Signed.Examples.rational_isabelle, Signed.run_rational _ _ ▸ signed ok view 1 (· * ·) _ one mul div⟩

end Rational

include ok in
theorem real (view : @Signed.V D a ≃ ℝ)
    (one : view (p.initial.value M Fin.elim0) = 1)
    (mul : ∀ x y, view (p.mul.value M Fin.elim0 x y) = view x * view y)
    (div : ∀ x y, view (p.div.value M Fin.elim0 x y) = view x / view y) (isa : Bool) :
    ∃ f, Signed.Examples.real isa = some f ∧
      Determines (.lam u) M Fin.elim0 (fun b e => view.symm (f (view b) (cast h e))) := by
  have law := signed ok view 1 (· * ·) (· / ·) one mul div
  rw [Signed.run_real] at law
  exact ⟨_, Signed.Examples.real_eq isa, law⟩

end Silmaril.Logic.Lem.Recursion.Native
