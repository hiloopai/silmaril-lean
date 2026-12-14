module

public import Silmaril.Calculi.Forth.Control.Denotation.Tree.Defs
import Silmaril.Semantics.Elgot.Transfer.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Embedding.Thms
import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.WeakTree.Thms

/-! # Erased λSSA evaluation with an unchanged world -/

public section
namespace Silmaril.Calculi.Forth.Control.Denotation.Proofs

open Elgot Isotope.LambdaSSA Isotope.LambdaSSA.Semantics

universe v
variable {W : Type} {m : Type → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]

/-- Running a state lift at one world and projecting the result recovers
the original computation. For iteration, retain that world on every back edge. -/
private def liftEmbedding (w : W) : Embedding m (StateT W m) where
  map := StateT.lift
  injective := by
    intro A x y eq
    have h := congrArg (fun f : StateT W m A => f.run w >>= pure ∘ Prod.fst) eq
    simpa only [StateT.run_lift, bind_assoc, pure_bind, Function.comp_apply, bind_pure] using h
  map_pure := by
    intro A a
    funext s
    exact pure_bind _ _
  map_bind := by
    intro A B x f
    apply StateT.ext
    intro s
    simp only [StateT.run_lift, StateT.run_bind, bind_assoc, pure_bind]
  map_iter := by
    intro A B f a
    apply StateT.ext
    intro s
    rw [StateT.run_lift, Elgot.StateT.run_iter]
    symm
    apply iter_transfer f _ (fun x => (x, s)) (fun y => .inl (y, s))
    intro x
    simp only [Elgot.StateT.body, StateT.run_lift, bind_assoc, pure_bind]
    apply bind_congr
    intro r
    cases r <;> rfl

variable {α Φ : Type} {E : Type v → Type v}

private theorem lift_diverge {A : Type} :
    StateT.lift (ITree.diverge : ITree.Tree E A) = (bad : StateT W (ITree.Tree E) A) := by
  apply StateT.ext
  intro s
  rw [StateT.run_lift, ITree.diverge_bind]
  exact (ITree.iterate_forever PUnit.unit).symm

theorem lift_region (raw : Interaction.Primitive E Φ α) (env : Env α) (r : Region Φ) (w : W) :
    (Erasure.region bad bad (liftPrimitive raw) env r).run w =
      (Interaction.region raw env r >>= fun out => pure (out, w)) := by
  have h := Erasure.region_embedding (liftEmbedding w) ITree.diverge ITree.diverge raw env r
  simp only [liftEmbedding, lift_diverge, Erasure.region_tree] at h
  exact (congrFun h w).symm

/-- A branch at zero adds only a label. Project it away to recover the term. -/
theorem lift_term (raw : Interaction.Primitive E Φ α) (env : Env α) (a : Tm Φ) (w : W) :
    (Erasure.term bad (liftPrimitive raw) env a).run w =
      (Interaction.term raw env a >>= fun out => pure (out, w)) := by
  have h := congrArg (fun t : ITree.Tree E (Interaction.Transfer α × W) =>
    t >>= fun p => pure (p.1.2, p.2)) (lift_region raw env (.br 0 a) w)
  simpa only [Erasure.region, Interaction.region, StateT.run_bind, StateT.run_pure,
    bind_assoc, pure_bind, Prod.mk.eta, bind_pure] using h

end Silmaril.Calculi.Forth.Control.Denotation.Proofs
