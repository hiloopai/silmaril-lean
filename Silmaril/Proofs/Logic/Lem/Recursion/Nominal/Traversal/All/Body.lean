module

public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.All.Defs
import Silmaril.Logic.Lem.Library.Lists.Equations.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Traversal.All.Proofs
open Core Elaboration Library.Lists

private theorem fold {w : World} (f : Fold.Resolved w .left) (δ : TyEnv 1) :
    letI := w.types; (foldRef f).eval w.runtime δ = @List.foldl Bool (δ 0).carrier :=
  letI := w.types
  (cast_eq _ _).trans (f.property (fun i => ((foldRef f).args i).denote δ))

theorem eval {w : World} (f : Fold.Resolved w .left) (c : Conj w)
    (law : ∀ a b, c.value Fin.elim0 a b = (a && b)) (δ : TyEnv 1) (p : (δ 0).carrier → Bool)
    (xs : List (δ 0).carrier) :
    @Term.value _ w.types _ _ w.runtime (body f c) δ p xs = xs.all p := by
  let _ := w.types
  let θ : TyEnv 0 := fun i => ((andRef c).args i).denote δ
  have conj : (andRef c).eval w.runtime δ = (fun a b => a && b) := by
    have ec : (andRef c).eval w.runtime δ = c.value θ := cast_eq _ _
    rw [ec]
    rw [show θ = Fin.elim0 from funext fun i => i.elim0]
    exact funext fun a => funext (law a)
  change (foldRef f).eval w.runtime δ (fun r e => (andRef c).eval w.runtime δ (p e) r) true xs = xs.all p
  rw [fold f δ, conj]
  exact Equations.all_eq p xs

theorem eval_inlined {w : World} (f : Fold.Resolved w .left) (on : w.rules.isSome)
    (δ : TyEnv 1) (p : (δ 0).carrier → Bool) (xs : List (δ 0).carrier) :
    @Term.value _ w.types _ _ w.runtime (inlined f) δ p xs = xs.all p := by
  let _ := w.types
  simp only [inlined, viaFold, Term.value, Term.eval, Term.eval_map, w.dataLaw on]
  change (foldRef f).eval w.runtime δ (fun r e => if p e then r else false) true xs = xs.all p
  have eq : (fun r e => if p e then r else false) = (fun r e => p e && r) := by
    funext r e
    cases p e <;> rfl
  rw [fold f δ]
  change xs.foldl (fun r e => if p e then r else false) true = xs.all p
  rw [eq]
  exact Equations.all_eq p xs

end Silmaril.Logic.Lem.Recursion.Nominal.Traversal.All.Proofs
