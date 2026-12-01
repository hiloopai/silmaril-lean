module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Example.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General.Example

/-! # Mixed reflection at a pair-of-atoms context

The context `pairCtx` holds one pair of atoms. It is neither atomic nor
layered. Completeness applies there (`pair_complete`). After splitting the
pair and asking for a reply, sending `succ` of the reply is separated from
sending `succ` of the second component.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)
open Mixed.Example (ReplyOp pureAtomic)

theorem pair_complete {t u : Tm Empty ReplyOp 1} {A : Ty Unit}
    (d : Derivation ReplyOp Γ₀ pairCtx t A) (e : Derivation ReplyOp Γ₀ pairCtx u A) :
    AbortEquiv false Γ₀ pairCtx t u A ↔ ValidAt false d e :=
  abortEquiv_iff_validAt pureAtomic d e

theorem reply_ne_second :
    ¬ ValidAt false (splitAskDerivation succReply) (splitAskDerivation succSecond) :=
  ExampleProofs.reply_ne_second

theorem reply_second_not_abortEquiv :
    ¬ AbortEquiv false Γ₀ pairCtx (splitAsk succReply) (splitAsk succSecond) .unit :=
  fun h => reply_ne_second ((pair_complete _ _).mp h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General.Example
