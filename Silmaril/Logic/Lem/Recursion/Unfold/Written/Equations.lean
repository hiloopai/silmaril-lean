module

public import Silmaril.Logic.Lem.Recursion.Unfold.Written.Tree

/-! # Actual states, a candidate table and the original recursive body -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Written
open Core Reconstruction.Expression Library.Lists Library.Structural
open Elaboration (World Scope)
variable {w : World} {s : Scope} {b : Source.Binding} (h : Header w s b)
  {I : TypeModel} {old : List TypeCtor} (m : (Maybe.group old).Realizes I)
  (M : Model w.frag)

noncomputable def value (δ : TyEnv 2) (g : Val δ ty) (f : Val δ producer) (x : State δ) : List (Item δ) :=
  (tree h).denote (ps := h.ps) M δ (meaning h m δ) ((((emptyEnv δ).push g).push f).push (a := .param 0) x)

def Guarded (g : Unfoldr.Family I) : Prop :=
  ∀ δ f x, Acc (Follows (Unfoldr.next m δ f)) x → g δ f x = value h m M δ (g δ) f x

end Silmaril.Logic.Lem.Recursion.Unfold.Written
