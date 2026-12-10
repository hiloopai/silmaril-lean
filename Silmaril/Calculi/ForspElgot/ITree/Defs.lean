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

end Silmaril.Calculi.ForspElgot
