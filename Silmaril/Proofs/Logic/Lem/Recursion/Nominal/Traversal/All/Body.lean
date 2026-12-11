module

public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.All.Defs
import Silmaril.Logic.Lem.Library.Lists.Equations.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Traversal.All.Proofs
open Core Elaboration Library.Lists

theorem eval {w : World} (f : Fold.Resolved w .left) (c : Conj w)
    (law : ∀ a b, c.value Fin.elim0 a b = (a && b)) (δ : TyEnv 1) (p : (δ 0).carrier → Bool)
    (xs : List (δ 0).carrier) :
    @Term.value _ w.types _ _ w.runtime (body f c) δ p xs = xs.all p := by
  let _ := w.types
  let η : TyEnv 2 := fun i => ((foldRef f).args i).denote δ
  have fold : (foldRef f).eval w.runtime δ = @List.foldl Bool (δ 0).carrier :=
    (cast_eq _ _).trans (f.property η)
  let θ : TyEnv 0 := fun i => ((andRef c).args i).denote δ
  have conj : (andRef c).eval w.runtime δ = (fun a b => a && b) := by
    have ec : (andRef c).eval w.runtime δ = c.value θ := cast_eq _ _
    rw [ec]
    rw [show θ = Fin.elim0 from funext fun i => i.elim0]
    exact funext fun a => funext (law a)
  change (foldRef f).eval w.runtime δ (fun r e => (andRef c).eval w.runtime δ (p e) r) true xs = xs.all p
  rw [fold, conj]
  exact Equations.all_eq p xs

end Silmaril.Logic.Lem.Recursion.Nominal.Traversal.All.Proofs
