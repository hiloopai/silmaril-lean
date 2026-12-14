module

public import Silmaril.Calculi.Forth.Denotation.Tree.Thms
public import Silmaril.Calculi.ForspElgot.Defs
import Silmaril.Proofs.Calculi.Forth.Denotation.Fusion

/-! # Naturality under iteration-preserving monad morphisms -/

public section
namespace Silmaril.Calculi.Forth.Denotation

open Effects Elgot ITree.Interpret

universe u v
variable {A N P W B : Type} {m : Type → Type u} {n : Type → Type v}
variable [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m] [Monad n] [Iterate n]
variable (φ : ForspElgot.IterHom m n) (h : HandlerM m A P W)

/-- Postcompose the event handler or map the entire interpretation.
This applies to all open trees, including infinite ones. -/
theorem map_fold (t : ITree.Tree (Event A P W) B) :
    φ.map (fold (eventHandler h) t) = fold (eventHandler (fun p st => φ.map (h p st))) t :=
  Proofs.map_fold φ h t

variable [LawfulMonad n] [LawfulElgotMonad n] (rules : Rules A N P)

theorem map_denote (c : Config A N P W) :
    φ.map (denote rules h c) = denote rules (fun p st => φ.map (h p st)) c := by
  rw [← fold_tree, map_fold, fold_tree]

theorem map_code (ws : Code A N P) (st : Store A W) :
    φ.map (code rules h ws st) = code rules (fun p s => φ.map (h p s)) ws st :=
  map_denote φ h rules (.start ws st.stack st.world)

end Silmaril.Calculi.Forth.Denotation
