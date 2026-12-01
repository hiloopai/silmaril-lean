module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Example.Defs

/-! # A lookup before a request and a lookup after it

This reuses the signature of `ReplyQuery.Example`: `ask` and `send` are
requests, `find : atom → atom + unit` is declared pure. The input is one atom
`x`.

The programs run `find(x)`, then `r ← ask()`, then a late lookup: either
`find(r)`, which uses the reply, or `find(x)`, which repeats the early key.
In the body, slot `0` is the late answer, slot `1` the reply, slot `2` the
early answer and slot `3` the input.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open ReplyQuery.Example

/-- The early lookup `find(x)`. -/
def findX : Query AskOp oneAtom := ⟨.find, .var 0 () rfl⟩

abbrev bodyCtx : BoundCtx (Ty Unit) 4 := ((oneAtom.snoc ansTy).snoc (.base ())).snoc ansTy

/-- Send the payload found by the early lookup. -/
def sendEarly : Tm Empty AskOp 4 := .case (.bv 2) (.op .send (.bv 0)) .unit

/-- Send the payload found by the late lookup. -/
def sendLate : Tm Empty AskOp 4 := .case (.bv 0) (.op .send (.bv 0)) .unit

def sendEarlyDerivation : Derivation AskOp Γ₀ bodyCtx sendEarly .unit :=
  .case (varDerivation 2 rfl) (sendDerivation 0 rfl) .unit

def sendLateDerivation : Derivation AskOp Γ₀ bodyCtx sendLate .unit :=
  .case (varDerivation 0 rfl) (sendDerivation 0 rfl) .unit

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Example
