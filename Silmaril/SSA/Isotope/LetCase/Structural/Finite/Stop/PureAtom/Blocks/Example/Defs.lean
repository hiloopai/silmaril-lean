module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Example.Defs

/-! # Query blocks of different lengths around a request

The signature is that of `ReplyQuery.Example`: `ask` and `send` are
requests, `find : atom → atom + unit` is declared pure, over one input atom
`x`. The two shapes compared are:
- `find(x); r ← ask(); find(r)`: an early block of one query and a late block
  of one query keyed on the reply. Its body slots are, from newest: the late
  answer, the reply, the early answer, then `x`.
- `r ← ask(); find(r); find(x)`: no early block and a late block of two, in
  which `find(x)` has moved across the request. Its body slots are, from
  newest: `find(x)`, `find(r)`, the reply, then `x`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open ReplyQuery.Example
open Interleave.Example

def earlyX : Fin 1 → Query AskOp oneAtom := fun _ => findX
def noEarly : Fin 0 → Query AskOp oneAtom := Fin.elim0
def lateR : Fin 1 → Query AskOp afterAsk := fun _ => findReply
def lateRX : Fin 2 → Query AskOp afterAsk := Query.pair findReply findInput

/-- Body context of `r ← ask(); find(r); find(x)`. -/
abbrev lateCtx : BoundCtx (Ty Unit) 4 := (afterAsk.snoc ansTy).snoc ansTy

/-- In `lateCtx`, send the payload of `find(r)`. -/
def sendReplyFound : Tm Empty AskOp 4 := .case (.bv 1) (.op .send (.bv 0)) .unit

def sendReplyFoundDerivation : Derivation AskOp Γ₀ lateCtx sendReplyFound .unit :=
  .case (varDerivation 1 rfl) (sendDerivation 0 rfl) .unit

/-- In `lateCtx`, send the payload of `find(x)`. -/
def sendInputFoundDerivation : Derivation AskOp Γ₀ lateCtx sendLate .unit :=
  .case (varDerivation 0 rfl) (sendDerivation 0 rfl) .unit

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks.Example
