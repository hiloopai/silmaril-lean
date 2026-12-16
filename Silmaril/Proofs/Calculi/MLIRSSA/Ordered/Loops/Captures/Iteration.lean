module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Defs

/-! Specialize tree uniformity to closing over a fixed lexical environment. -/

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Proofs

open _root_.SSA (Tree)

variable {A X X' Y Y' : Type} {R : A → Type}

private theorem reindex (f : X → Tree R (Y ⊕ X)) (g : X' → Tree R (Y ⊕ X')) (i : X → X')
    (eq : ∀ x, Tree.bind (f x) (Sum.elim (fun y => Tree.ret (.inl y)) (fun x => Tree.ret (.inr (i x)))) =
      g (i x)) (x : X) : Tree.dagger f x = Tree.dagger g (i x) := by
  rw [Tree.dagger_eq_iter, Tree.dagger_eq_iter]
  exact congrFun ((Tree.contMonad R).iter_unif (fun p : PUnit × X => i p.2)
    (fun p => f p.2) (fun p => g p.2) (funext fun p => eq p.2)) (.unit, x)

/-- Change both the carry and the exit representation. The hypotheses
need only hold on the image of the carry map. -/
theorem transport (f : X → Tree R (Y ⊕ X)) (g : X' → Tree R (Y' ⊕ X'))
    (i : X → X') (e : Y → Y')
    (eq : ∀ x, g (i x) = Tree.bind (f x) (fun r => Tree.ret (r.map e i))) (x : X) :
    Tree.dagger g (i x) = Tree.bind (Tree.dagger f x) (fun y => Tree.ret (e y)) := by
  rw [Tree.dagger_bind]
  symm
  refine reindex _ _ i ?_ x
  intro p
  rw [eq, Tree.bind_assoc]
  refine congrArg _ (funext fun r => ?_)
  cases r <;> simp only [Sum.elim_inl, Sum.elim_inr, Tree.ret_bind] <;> rfl

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Proofs
