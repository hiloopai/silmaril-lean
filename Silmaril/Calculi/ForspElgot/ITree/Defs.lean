module

public import Silmaril.Calculi.ForspElgot.Defs
public import Silmaril.Calculi.ForspITree.Thms
public import Silmaril.Semantics.ITreeInterpret.Thms

/-! # Interpreting Forsp primitive events -/

@[expose] public section
namespace Silmaril.Calculi.ForspElgot

open Forsp Elgot

universe u

variable {S D P W : Type} {m : Type → Type u}

/-- Reify a primitive as a request for a reply. -/
def request : HandlerM (ITree.Tree (ForspITree.Event S D P W)) S D P (Env S D P) (Stack S D P) W :=
  fun p st => ITree.trigger (.prim p st)

/-- Interpret primitive events without consulting the machine or its code. -/
def eventHandler (h : HandlerM m S D P (Env S D P) (Stack S D P) W) :
    ITree.Interpret.Handler (ForspITree.Event S D P W) m
  | _, .prim p st => h p st

/-- Open interpretation, independent of a primitive specification. -/
def openTree (rules : Rules S W) :
    Interpretation (Carriers.lists S D P W) (ITree.Tree (ForspITree.Event S D P W)) :=
  ⟨rules, request⟩

/-- The canonical event fold as an iteration-preserving monad morphism. -/
noncomputable def foldHom [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
    (h : HandlerM m S D P (Env S D P) (Stack S D P) W) :
    IterHom (ITree.Tree (ForspITree.Event S D P W)) m :=
  let F := ITree.Interpret.foldHom (E := ForspITree.Event S D P W) (m := m) (eventHandler h)
  ⟨F.map, F.map_pure, F.map_bind, F.map_iter⟩

end Silmaril.Calculi.ForspElgot
