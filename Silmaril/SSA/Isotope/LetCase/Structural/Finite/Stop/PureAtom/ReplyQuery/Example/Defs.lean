module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Defs

/-! # Looking up a reply

`ask : unit → atom` and `send : atom → unit` are requests.
`find : atom → atom + unit` is declared pure. The input context has one atom
`x`.

- `askThen q` asks, binds the queries `q` over the reply `r` (slot `0`) and
  the input `x` (slot `1`), and sends the payload of the newest answer when
  it finds one.
- `onReply` looks up the reply: `ask(); find(r)`.
- `onInput` looks up the input: `ask(); find(x)`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Example

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

inductive AskOp where
  | ask
  | find
  | send
  deriving DecidableEq

instance : HasTy AskOp (Ty Unit) where
  src
    | .ask => .unit
    | .find => .base ()
    | .send => .base ()
  trg
    | .ask => .base ()
    | .find => .coprod (.base ()) .unit
    | .send => .unit

instance : HasEff AskOp Bool where
  eff
    | .ask => true
    | .find => false
    | .send => true

abbrev oneAtom : BoundCtx (Ty Unit) 1 := BoundCtx.nil.snoc (.base ())

/-- After the request: slot `0` is the reply, slot `1` the input. -/
abbrev afterAsk : BoundCtx (Ty Unit) 2 := oneAtom.snoc (.base ())

abbrev ansTy : Ty Unit := .coprod (.base ()) .unit

def askArg : Symbol oneAtom (instrSrc (τ := Ty Unit) AskOp.ask) := .unit

/-- After two requests: slots `0` and `1` are the replies, slot `2` the input. -/
abbrev afterTwo : BoundCtx (Ty Unit) 3 := afterAsk.snoc (.base ())

def askAgain : Symbol afterAsk (instrSrc (τ := Ty Unit) AskOp.ask) := .unit

def findReply : Query AskOp afterAsk := ⟨.find, .var 0 () rfl⟩
def findInput : Query AskOp afterAsk := ⟨.find, .var 1 () rfl⟩

def onReply : Fin 1 → Query AskOp afterAsk := fun _ => findReply
def onInput : Fin 1 → Query AskOp afterAsk := fun _ => findInput

/-- Send the payload of the newest answer when it finds one. -/
def sendFound : Tm Empty AskOp 3 := .case (.bv 0) (.op .send (.bv 0)) .unit

def sendDerivation {n : Nat} {Δ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Δ.get j = .base ()) :
    Derivation AskOp Γ₀ Δ (.op .send (.bv j)) .unit :=
  .op (f := AskOp.send) (varDerivation j hj)

def sendFoundDerivation : Derivation AskOp Γ₀ (afterAsk.snoc ansTy) sendFound .unit :=
  .case (varDerivation 0 rfl) (sendDerivation 0 rfl) .unit

/-- Ask, look up `q`, and send what is found. -/
def askThen (q : Fin 1 → Query AskOp afterAsk) : Tm Empty AskOp 1 :=
  .let₁ (.op .ask (askArg.term (Φ := AskOp))) (bindQueries q sendFound)

def askThenDerivation (q : Fin 1 → Query AskOp afterAsk)
    (d : Derivation AskOp Γ₀ (answerCtx afterAsk q) sendFound .unit) :
    Derivation AskOp Γ₀ oneAtom (askThen q) .unit :=
  .let₁ (.op (f := AskOp.ask) askArg.derivation) (bindDerivation q d)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Example
