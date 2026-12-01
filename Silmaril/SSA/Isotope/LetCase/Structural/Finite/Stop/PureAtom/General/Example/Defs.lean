module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Example.Defs

/-! # A mixed continuation at a pair-of-atoms context

The bound context has one slot holding a pair of atoms. This context is not
atomic and not layered. The term splits the pair, asks for a reply, and sends
`succ` of either the reply or the second component.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open Mixed.Example (ReplyOp)

/-- One slot holding a pair of atoms. -/
abbrev pairCtx : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.product (.base ()) (.base ()))

/-- After splitting: slot `0` is the second component and slot `1` the first. -/
abbrev splitCtx : BoundCtx (Ty Unit) 3 := (pairCtx.snoc (.base ())).snoc (.base ())

/-- After `ask`: slot `0` is the reply and slot `1` the second component. -/
abbrev askCtx : BoundCtx (Ty Unit) 4 := splitCtx.snoc (.base ())

abbrev Value := Free ReplyOp false askCtx (.base ())

def succReply : Value := .app ReplyOp.succ rfl (prodTy_base ()) () (.here ()) (.var 0 () rfl)

def succSecond : Value := .app ReplyOp.succ rfl (prodTy_base ()) () (.here ()) (.var 1 () rfl)

/-- Ask, then send a pure value over the reply context. -/
def askBody (v : Value) : Tm Empty ReplyOp 3 := .let₁ (.op .ask .unit) (.op .send v.term)

def askBodyDerivation (v : Value) : Derivation ReplyOp Γ₀ splitCtx (askBody v) .unit :=
  .let₁ (.op (f := ReplyOp.ask) (Free.unit : Free ReplyOp false splitCtx .unit).derivation)
    (.op (f := ReplyOp.send) v.derivation)

/-- Split the pair, then ask and send. -/
def splitAsk (v : Value) : Tm Empty ReplyOp 1 := .let₂ (.bv 0) (askBody v)

def splitAskDerivation (v : Value) : Derivation ReplyOp Γ₀ pairCtx (splitAsk v) .unit :=
  .let₂ (A := .base ()) (B := .base ()) (varDerivation 0 rfl) (askBodyDerivation v)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General.Example
