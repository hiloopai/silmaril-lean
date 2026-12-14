module

public import Silmaril.Calculi.Forth.Denotation.Defs
public import Silmaril.Calculi.Forth.Effects.Models
public import Silmaril.Semantics.ElgotMonads.Thms

/-! # Observing Forth in the powerset monad -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Denotation

open Effects Elgot
open scoped Elgot.Nondet

/-- Interpret primitives by their sets of allowed replies. -/
def relational {A P W : Type} (spec : PrimSpec A P W) : HandlerM SetM A P W :=
  fun p st => {r | spec p st r}

/-- The ordinary pure and bind laws for powerset membership. -/
def support : Support SetM where
  returns t a := a ∈ₘ t
  pure_iff _ _ := Nondet.mem_pure_iff.trans eq_comm
  bind_iff _ _ _ := Nondet.mem_bind_iff

end Silmaril.Calculi.Forth.Denotation
