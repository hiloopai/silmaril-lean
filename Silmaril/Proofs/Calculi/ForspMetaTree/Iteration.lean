module

public import Silmaril.Semantics.Elgot.Partition.Thms

/-! # Iteration along a span of state spaces -/

public section
namespace Silmaril.Calculi.ForspMetaTree.Proofs
open Elgot

universe u v
variable {m : Type u → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable {A B C D X : Type u}

theorem iterSquare (f : A → m (B ⊕ A)) (g : C → m (D ⊕ C)) (h : A → C) (j : B → D)
    (comm : ∀ a, Sum.map j h <$> f a = g (h a)) (a : A) :
    j <$> iter f a = iter g (h a) := by
  have square : (mapReturn f (liftPure j) >=> liftPure (Sum.map id h)) = (liftPure h >=> g) := by
    funext x
    simp only [Bind.kleisliRight, mapReturn, liftPure, Function.comp_apply, bind_assoc, pure_bind]
    rw [← comm, map_eq_pure_bind]
    congr 1
    funext res
    cases res <;> simp
  have hu := LawfulElgotMonad.uniformity (mapReturn f (liftPure j)) g h square
  rw [← LawfulElgotMonad.naturality] at hu
  simpa only [Bind.kleisliRight, liftPure, Function.comp_def, pure_bind, map_eq_pure_bind] using congrFun hu a

/-- A common computational witness for each joint state suffices. No
termination hypothesis or uniqueness of arbitrary fixed points is needed. -/
theorem iterSpan (f : A → m (B ⊕ A)) (g : C → m (D ⊕ C)) (l : X → A) (r : X → C) (j : B → D)
    (span : ∀ x, ∃ z : m (B ⊕ X),
      Sum.map id l <$> z = f (l x) ∧ Sum.map j r <$> z = g (r x)) (x : X) :
    iter g (r x) = j <$> iter f (l x) := by
  choose k hl hr using span
  rw [← iterSquare k g r j hr, ← iterSquare k f l id hl, id_map]

end Silmaril.Calculi.ForspMetaTree.Proofs
