module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.ITree.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.Erasure.Defs

/-! # Named lexical execution with the same shape checks as erased LambdaSSA -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Semantics.Erasure (Primitive)

universe u v

/-- A named evaluator with the same constructors and failure policy as the
erased Isotope evaluator. -/
def erasureModel {m : Type u → Type u} [Monad m] {F : Type v} {α : Type u}
    (raw : Primitive m F α) (bad : {A : Type u} → m A) : Model F m (Value α) where
  unit := .unit
  pair := .pair
  inl := .inl
  inr := .inr
  unpair
    | .pair a b => pure (a, b)
    | _ => bad
  split
    | .inl a => pure (.inl a)
    | .inr b => pure (.inr b)
    | _ => bad
  app := raw
  abort _ := bad

end Silmaril.Isotope.Bridge.NamedFlat
