module

public import Silmaril.Calculi.Forth.Denotation.Composition.Thms
public import Silmaril.Calculi.Forth.Denotation.Fusion.Thms
public import Silmaril.Calculi.Forth.Denotation.Relational.Thms

/-! # Unbounded Forth denotations, composition and operational adequacy -/

public section
namespace Silmaril.Calculi.Forth.Denotation

open Effects Elgot
open scoped Elgot.Nondet

universe v
variable {A N P W : Type} {m : Type → Type v}
variable [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]

/-- Finite operational adequacy transfers to an observation of another
model if the observation preserves iteration and agrees on primitives. -/
theorem observed_denote (φ : ForspElgot.IterHom m SetM) (rules : Rules A N P)
    (h : HandlerM m A P W) (spec : PrimSpec A P W)
    (agree : (fun p st => φ.map (h p st)) = relational spec)
    (c : Config A N P W) (o : Reply A W) :
    o ∈ₘ φ.map (denote rules h c) ↔ Exec rules spec c o := by
  rw [map_denote, agree, mem_denote]

end Silmaril.Calculi.Forth.Denotation
