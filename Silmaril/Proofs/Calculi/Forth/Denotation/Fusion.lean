module

public import Silmaril.Calculi.Forth.Denotation.Tree.Thms
public import Silmaril.Calculi.ForspElgot.Defs

/-! # Changing the effect interpretation of an open tree -/

public section
namespace Silmaril.Calculi.Forth.Denotation.Proofs

open Effects Elgot ITree.Interpret

universe u v
variable {A P W B : Type} {m : Type → Type u} {n : Type → Type v}
variable [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m] [Monad n] [Iterate n]

theorem map_fold (φ : ForspElgot.IterHom m n) (h : HandlerM m A P W)
    (t : ITree.Tree (Event A P W) B) :
    φ.map (fold (eventHandler h) t) = fold (eventHandler (fun p st => φ.map (h p st))) t := by
  let F := foldHom (E := Event A P W) (m := m) (eventHandler h)
  let G : Hom (E := Event A P W) (m := n) (eventHandler (fun p st => φ.map (h p st))) :=
    { map := fun x => φ.map (F.map x)
      map_pure := fun x => by rw [F.map_pure, φ.map_pure]
      map_bind := fun x k => by rw [F.map_bind, φ.map_bind]
      map_iter := fun f a => by rw [F.map_iter, φ.map_iter]
      map_trigger := fun e => by rw [F.map_trigger]; cases e; rfl }
  exact G.unique t

end Silmaril.Calculi.Forth.Denotation.Proofs
