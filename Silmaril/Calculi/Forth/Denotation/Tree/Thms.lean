module

public import Silmaril.Calculi.Forth.Denotation.Tree.Defs
import Silmaril.Proofs.Calculi.Forth.Denotation.Tree

/-! # Open trees and their complete Elgot interpretations -/

public section
namespace Silmaril.Calculi.Forth.Denotation

open Effects Elgot

variable {A N P W : Type} {rules : Rules A N P} {c rest : Config A N P W}
variable {r : Result A N P W} {p : P}

theorem tree_unfold (rules : Rules A N P) (c : Config A N P W) :
    tree rules c = stepM rules request c >>= Sum.elim ITree.ret (tree rules) :=
  congrFun (LawfulElgotMonad.fixpoint (stepM rules request)) c

theorem tree_step (hd : dispatch rules c = .step r) :
    tree rules c = Sum.elim ITree.ret (tree rules) r := by
  rw [tree_unfold, stepM, hd]
  exact pure_bind _ _

theorem tree_request (hd : dispatch rules c = .request p rest) :
    tree rules c = ITree.vis (.prim p rest.store)
      (fun a => Sum.elim ITree.ret (tree rules) (resume rest a)) := by
  rw [tree_unfold, stepM, hd]
  simp [request]
  exact funext fun _ => pure_bind _ _

/-- The signature has just one response type. All observation depths,
and hence the whole weak tree, admit small representations. -/
instance {B : Type} : Small.{0} (ITree.Tree (Event A P W) B) := Proofs.smallTree

universe v
variable {m : Type → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]

/-- The independent fold handles visible effects and silent divergence.
It agrees with direct interpretation even on infinite executions. -/
theorem fold_tree (rules : Rules A N P) (h : HandlerM m A P W) (c : Config A N P W) :
    ITree.Interpret.fold (eventHandler h) (tree rules c) = denote rules h c :=
  Proofs.fold_tree rules h c

theorem fold_code (rules : Rules A N P) (h : HandlerM m A P W)
    (ws : Code A N P) (st : Store A W) :
    ITree.Interpret.fold (eventHandler h) (code rules request ws st) = code rules h ws st :=
  fold_tree rules h (.start ws st.stack st.world)

/-- Every monad and iteration morphism realizing the event handler has
the same action on the open Forth tree. -/
theorem interpret_tree (rules : Rules A N P) (h : HandlerM m A P W)
    (F : ITree.Interpret.Hom (E := Event A P W) (m := m) (eventHandler h)) (c : Config A N P W) :
    F.map (tree rules c) = denote rules h c :=
  (F.unique _).trans (fold_tree rules h c)

end Silmaril.Calculi.Forth.Denotation
