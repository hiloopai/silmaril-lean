module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Named.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Example.Defs

/-! # A named context with an accessible atom and a hidden empty slot -/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.Named.Example

open LocallyNameless (Derivation Tm)
open Stop.Example (ReplyOp)

/-- The name `()` reaches an atom; the newest slot is anonymous and empty. -/
abbrev hiddenCtx : Ctx Unit (Ty Unit) := (Ctx.nil.snoc (some ()) (.base ())).snoc none .empty

/-- The same named atom, without the hidden slot. -/
abbrev visibleCtx : Ctx Unit (Ty Unit) := Ctx.nil.snoc (some ()) (.base ())

abbrev bit : Ty Unit := .coprod .unit .unit

def left : Tm Unit ReplyOp 0 := .inl .unit

def right : Tm Unit ReplyOp 0 := .inr .unit

def leftDerivation : Derivation ReplyOp hiddenCtx .nil left bit := .inl .unit

def rightDerivation : Derivation ReplyOp hiddenCtx .nil right bit := .inr .unit

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.Named.Example
