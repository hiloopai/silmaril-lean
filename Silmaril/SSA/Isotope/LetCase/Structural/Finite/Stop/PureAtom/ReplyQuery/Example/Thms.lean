module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Example

/-! # Looking up a reply

`ask : unit → atom` and `send` are requests, and `find : atom → atom + unit`
is declared pure.

- `complete`: after `r ← ask()`, any two lists of `find` queries over `r` and
  the input `x`, followed by product-calling bodies, are valid-equal exactly
  when natively equal.
- `reply_ne_input`: `ask(); find(r)` and `ask(); find(x)`, each followed by
  sending the found payload, are separated.
  - Fix the admissible choice that finds `input 5` on key `input 1` and
    `input 6` on key `input 0`.
  - At input `x = input 0`, both whole runs agree in that model by validity.
  - Cancelling `ask` at the reply `input 1`, in the same model, leaves two
    different sends.
- `complete_two_asks`: with two shared `ask` heads, both cancel in turn and
  the queries may use both replies.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := AskOp) false := ExampleProofs.pureSum

theorem complete {k k' : Nat} (q : Fin k → Query AskOp afterAsk) (q' : Fin k' → Query AskOp afterAsk)
    (hq : ∀ i, (q i).op = AskOp.find) (hq' : ∀ i, (q' i).op = AskOp.find)
    {body : Tm Empty AskOp (2 + k)} {body' : Tm Empty AskOp (2 + k')} {D : Ty Unit}
    (d : Derivation AskOp Γ₀ (answerCtx _ q) body D)
    (d' : Derivation AskOp Γ₀ (answerCtx _ q') body' D)
    (hb : ProdCalls (α := Unit) false body) (hb' : ProdCalls (α := Unit) false body') :
    AbortEquiv false Γ₀ oneAtom (.let₁ (.op .ask (askArg.term (Φ := AskOp))) (bindQueries q body))
        (.let₁ (.op .ask (askArg.term (Φ := AskOp))) (bindQueries q' body')) D ↔
      ValidAt false (.let₁ (.op (f := AskOp.ask) askArg.derivation) (bindDerivation q d))
        (.let₁ (.op (f := AskOp.ask) askArg.derivation) (bindDerivation q' d')) :=
  request_lists_iff pureSum ExampleProofs.ask_effectful askArg q q'
    (fun i => by rw [hq i]; exact ExampleProofs.find_pure)
    (fun i => by rw [hq i]; exact ExampleProofs.find_not_prod)
    (fun i => by rw [hq' i]; exact ExampleProofs.find_pure)
    (fun i => by rw [hq' i]; exact ExampleProofs.find_not_prod) d d' hb hb'

theorem reply_ne_input :
    ¬ ValidAt false (askThenDerivation onReply sendFoundDerivation)
      (askThenDerivation onInput sendFoundDerivation) :=
  ExampleProofs.reply_ne_input

theorem complete_two_asks {k k' : Nat} (q : Fin k → Query AskOp afterTwo)
    (q' : Fin k' → Query AskOp afterTwo)
    (hq : ∀ i, (q i).op = AskOp.find) (hq' : ∀ i, (q' i).op = AskOp.find)
    {body : Tm Empty AskOp (3 + k)} {body' : Tm Empty AskOp (3 + k')} {D : Ty Unit}
    (d : Derivation AskOp Γ₀ (answerCtx _ q) body D)
    (d' : Derivation AskOp Γ₀ (answerCtx _ q') body' D)
    (hb : ProdCalls (α := Unit) false body) (hb' : ProdCalls (α := Unit) false body')
    (h : ValidAt false
      (.let₁ (.op (f := AskOp.ask) askArg.derivation)
        (.let₁ (.op (f := AskOp.ask) askAgain.derivation) (bindDerivation q d)))
      (.let₁ (.op (f := AskOp.ask) askArg.derivation)
        (.let₁ (.op (f := AskOp.ask) askAgain.derivation) (bindDerivation q' d')))) :
    AbortEquiv false Γ₀ oneAtom
      (.let₁ (.op .ask (askArg.term (Φ := AskOp)))
        (.let₁ (.op .ask (askAgain.term (Φ := AskOp))) (bindQueries q body)))
      (.let₁ (.op .ask (askArg.term (Φ := AskOp)))
        (.let₁ (.op .ask (askAgain.term (Φ := AskOp))) (bindQueries q' body'))) D :=
  ExampleProofs.complete_two_asks q q' hq hq' d d' hb hb' h

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Example
