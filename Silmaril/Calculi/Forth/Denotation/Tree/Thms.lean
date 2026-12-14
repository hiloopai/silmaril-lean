module

public import Silmaril.Calculi.Forth.Denotation.Defs

/-! # Observing one round of the open tree -/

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

end Silmaril.Calculi.Forth.Denotation
