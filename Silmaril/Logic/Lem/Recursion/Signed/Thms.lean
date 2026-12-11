module

public import Silmaril.Logic.Lem.Recursion.Signed.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Signed.Solutions

/-! # Unique expansion under the signed unfolding law -/

public section
namespace Silmaril.Logic.Lem.Recursion.Signed
open Core

theorem run_eq {α : Type} (z : α) (mul div : α → α → α) :
    run z mul div = step z mul div (run z mul div) :=
  funext fun b => funext fun e => run.eq_1 z mul div b e

variable {F : Fragment} {a i : Ty 0} {D : TypeModel} {M : Model F} {h : @V D i = Int}
  {p : Program F a} {u : Body F a i}

theorem Program.solves_iff (ok : p.Validates M h u) (f : @V D (type a i)) :
    f = unfoldBody M u f ↔ f = p.value M h :=
  Proofs.solves_iff ok f

theorem Program.valid_iff (ok : p.Validates M h u) (v : Model (Spine.decl (type a i))) :
    Valid u (M.sum v) ↔ v = p.table M h :=
  Proofs.valid_iff ok v

/-- Only preservation of the three base operations is needed to
read the answer in another carrier. No inverse for the view is required. -/
theorem Program.map_solution (ok : p.Validates M h u) (f : @V D (type a i)) (hf : f = unfoldBody M u f)
    {α : Type} (view : @V D a → α) (z : α) (mul div : α → α → α)
    (initial : view (p.initial.value M Fin.elim0) = z)
    (pos : ∀ x y, view (p.mul.value M Fin.elim0 x y) = mul (view x) (view y))
    (neg : ∀ x y, view (p.div.value M Fin.elim0 x y) = div (view x) (view y))
    (b : @V D a) (e : Int) : view (atInt h f b e) = run z mul div (view b) e :=
  Proofs.map_solution ok f hf view z mul div initial pos neg b e

end Silmaril.Logic.Lem.Recursion.Signed
