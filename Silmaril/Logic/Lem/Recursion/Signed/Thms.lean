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

end Silmaril.Logic.Lem.Recursion.Signed
