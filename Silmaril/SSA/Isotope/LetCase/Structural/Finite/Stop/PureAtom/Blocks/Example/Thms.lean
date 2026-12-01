module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks.Example

/-! # Query blocks of different lengths around a request

This compares `find(x); r ← ask(); find(r)`, with blocks of lengths one and
one, against `r ← ask(); find(r); find(x)`, with blocks of lengths zero and
two.

- `complete`: `blocks_iff` for these schedules, with any product-calling
  bodies.
- `reply_equiv`: sending the payload of the reply-keyed `find(r)` is
  natively equal across the two schedules.
- `input_equiv`: sending the payload of `find(x)` is natively equal across
  the two schedules, even though `find(x)` moves across the request.
- `reply_ne_input`: sending the reply-keyed payload in the first schedule is
  separated from sending the input-keyed payload in the second. This
  transfers `Interleave.Example.late_ne_early` along the replays.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)
open ReplyQuery.Example
open Interleave.Example

theorem complete {body body' : Tm Empty AskOp 4} {D : Ty Unit}
    (d : Derivation AskOp Γ₀ (blocksCtx earlyX AskOp.ask lateR) body D)
    (d' : Derivation AskOp Γ₀ (blocksCtx noEarly AskOp.ask lateRX) body' D)
    (hb : ProdCalls (α := Unit) false body) (hb' : ProdCalls (α := Unit) false body') :
    AbortEquiv false Γ₀ oneAtom (interleaveBlocks earlyX AskOp.ask askArg lateR body)
        (interleaveBlocks noEarly AskOp.ask askArg lateRX body') D ↔
      ValidAt false (interleaveBlocksDerivation earlyX AskOp.ask askArg lateR d)
        (interleaveBlocksDerivation noEarly AskOp.ask askArg lateRX d') :=
  blocks_iff ExampleProofs.pureSum ExampleProofs.ask_effectful askArg earlyX noEarly lateR lateRX
    (fun _ => ExampleProofs.find_good) (fun i => i.elim0) (fun _ => ExampleProofs.find_good)
    ExampleProofs.lateRX_good d d' hb hb'

theorem reply_equiv :
    AbortEquiv false Γ₀ oneAtom (interleaveBlocks earlyX AskOp.ask askArg lateR sendLate)
      (interleaveBlocks noEarly AskOp.ask askArg lateRX sendReplyFound) .unit :=
  ExampleProofs.reply_equiv

theorem input_equiv :
    AbortEquiv false Γ₀ oneAtom (interleaveBlocks earlyX AskOp.ask askArg lateR sendEarly)
      (interleaveBlocks noEarly AskOp.ask askArg lateRX sendLate) .unit :=
  ExampleProofs.input_equiv

theorem reply_ne_input :
    ¬ ValidAt false (interleaveBlocksDerivation earlyX AskOp.ask askArg lateR sendLateDerivation)
      (interleaveBlocksDerivation noEarly AskOp.ask askArg lateRX sendInputFoundDerivation) :=
  ExampleProofs.reply_ne_input

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks.Example
