module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Example

/-! # A reply fed to a pure operator, then consumed by a request

`ask` replies with an atom, `succ` is declared pure and `send` consumes an
atom. Binding `succ` of the reply before sending it replays natively. Sending
`succ` of the reply is separated from sending `succ` of the original input:
the reply is tested with a fresh input tag.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Example

open LocallyNameless (AbortEquiv)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem pureAtomic : PureAtomic (α := Unit) (Φ := ReplyOp) false :=
  ExampleProofs.pureAtomic

theorem oneAtom_atomic : Atomic oneAtom :=
  ExampleProofs.oneAtom_atomic

theorem askBindSend_abortEquiv :
    AbortEquiv false Γ₀ oneAtom askBindSend (askThen succReply) .unit :=
  ExampleProofs.askBindSend_abortEquiv

theorem askBindSend_validAt : ValidAt false askBindSendDerivation (askThenDerivation succReply) :=
  validAt_of_abortEquiv _ _ askBindSend_abortEquiv

theorem reply_ne_input :
    ¬ ValidAt false (askThenDerivation succReply) (askThenDerivation succInput) :=
  ExampleProofs.reply_ne_input

theorem reply_input_not_abortEquiv :
    ¬ AbortEquiv false Γ₀ oneAtom (askThen succReply) (askThen succInput) .unit :=
  fun h => reply_ne_input ((abortEquiv_iff_validAt pureAtomic oneAtom_atomic _ _).mp h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Example
