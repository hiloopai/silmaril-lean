module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Defs

/-! # An effectful reply fed to a declared-pure operator -/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

/-- `ask` replies with an atom and `send` consumes one; `succ` is declared pure. -/
inductive ReplyOp where
  | ask
  | succ
  | send
  deriving DecidableEq

instance : HasTy ReplyOp (Ty Unit) where
  src
    | .ask => .unit
    | .succ => .base ()
    | .send => .base ()
  trg
    | .ask => .base ()
    | .succ => .base ()
    | .send => .unit

/-- Only `succ` passes the purity test `false`. -/
instance : HasEff ReplyOp Bool where
  eff
    | .ask => true
    | .succ => false
    | .send => true

/-- The original input atom. -/
abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

/-- After `ask`: the reply is slot `0` and the original input is slot `1`. -/
abbrev replyCtx : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())

abbrev Value := Free ReplyOp false replyCtx (.base ())

/-- `succ` of the reply. -/
def succReply : Value := .app ReplyOp.succ rfl (prodTy_base ()) () (.here ()) (.var 0 () rfl)

/-- `succ` of the original input. -/
def succInput : Value := .app ReplyOp.succ rfl (prodTy_base ()) () (.here ()) (.var 1 () rfl)

/-- Ask, then send a pure value over the reply context. -/
def askThen (v : Value) : Tm Empty ReplyOp 1 := .let₁ (.op .ask .unit) (.op .send v.term)

def askThenDerivation (v : Value) :
    Derivation ReplyOp Γ₀ oneAtom (askThen v) .unit :=
  .let₁ (.op (f := ReplyOp.ask) (Free.unit : Free ReplyOp false oneAtom .unit).derivation)
    (.op (f := ReplyOp.send) v.derivation)

/-- Ask, bind `succ` of the reply, then send it. -/
def askBindSend : Tm Empty ReplyOp 1 :=
  .let₁ (.op .ask .unit) (.let₁ (.op .succ (.bv 0)) (.op .send (.bv 0)))

def askBindSendDerivation : Derivation ReplyOp Γ₀ oneAtom askBindSend .unit :=
  .let₁ (.op (f := ReplyOp.ask) .unit)
    (.let₁ (.op (f := ReplyOp.succ) (varDerivation 0 rfl))
      (.op (f := ReplyOp.send) (varDerivation 0 rfl)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Example
