module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Example.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks

/-! # Proofs for query blocks of different lengths -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Refinement Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open ReplyQuery.Example
open Interleave.Example

theorem pureSum : PureSum (α := Unit) (Φ := AskOp) false := by
  intro f hf
  cases f with
  | ask => cases hf
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | send => cases hf

theorem ask_effectful : ¬ IsPure (false : Bool) AskOp.ask := fun h => by cases h

theorem find_good : IsPure (false : Bool) AskOp.find ∧
    ¬ ProdTy (instrTrg (τ := Ty Unit) AskOp.find) := ⟨rfl, id⟩

theorem lateRX_good (i : Fin 2) : IsPure (false : Bool) (lateRX i).op ∧
    ¬ ProdTy (instrTrg (τ := Ty Unit) (lateRX i).op) := by
  cases i using Fin.cases <;> exact find_good

/-- The common request-first list: `find(x)`, then `find(r)`. -/
def common : Fin 2 → Query AskOp afterAsk := Query.pair findInput findReply

def toLateRX : Fin 2 → Fin 2 := Fin.cases 1 (fun _ => 0)

theorem toLateRX_spec (i : Fin 2) : common (toLateRX i) = lateRX i := by
  cases i using Fin.cases <;> rfl

theorem common_pure (j : Fin 2) : IsPure (false : Bool) (common j).op := by
  cases j using Fin.cases <;> rfl

/-- Sending the payload of `find(r)`: the one-plus-one schedule and the
request-first schedule with `find(x)` moved after the request are natively
equal. -/
theorem reply_equiv :
    AbortEquiv false Γ₀ oneAtom (interleaveBlocks earlyX AskOp.ask askArg lateR sendLate)
      (interleaveBlocks noEarly AskOp.ask askArg lateRX sendReplyFound) .unit :=
  .equiv ((BlocksProofs.blocks_normal (pe := false) earlyX AskOp.ask askArg lateR common
    (fun _ => 0) (fun _ => 1) (fun _ => rfl) (fun _ => rfl) (fun _ => find_good.1)
    (fun _ => find_good.1) common_pure sendLateDerivation).trans
    (BlocksProofs.blocks_normal (pe := false) noEarly AskOp.ask askArg lateRX common
      Fin.elim0 toLateRX (fun i => i.elim0) toLateRX_spec (fun i => i.elim0)
      (fun i => (lateRX_good i).1) common_pure sendReplyFoundDerivation).symm)

/-- Sending the payload of `find(x)`: the same two schedules are natively
equal, through the early key moving across the request. -/
theorem input_equiv :
    AbortEquiv false Γ₀ oneAtom (interleaveBlocks earlyX AskOp.ask askArg lateR sendEarly)
      (interleaveBlocks noEarly AskOp.ask askArg lateRX sendLate) .unit :=
  .equiv ((BlocksProofs.blocks_normal (pe := false) earlyX AskOp.ask askArg lateR common
    (fun _ => 0) (fun _ => 1) (fun _ => rfl) (fun _ => rfl) (fun _ => find_good.1)
    (fun _ => find_good.1) common_pure sendEarlyDerivation).trans
    (BlocksProofs.blocks_normal (pe := false) noEarly AskOp.ask askArg lateRX common
      Fin.elim0 toLateRX (fun i => i.elim0) toLateRX_spec (fun i => i.elim0)
      (fun i => (lateRX_good i).1) common_pure sendInputFoundDerivation).symm)

/-- Across the two schedules, sending the reply-keyed payload is separated
from sending the input-keyed one. -/
theorem reply_ne_input :
    ¬ ValidAt false (interleaveBlocksDerivation earlyX AskOp.ask askArg lateR sendLateDerivation)
      (interleaveBlocksDerivation noEarly AskOp.ask askArg lateRX sendInputFoundDerivation) := by
  intro h
  have toBlocks : ValidAt false
      (interleaveDerivation findX AskOp.ask askArg findReply sendLateDerivation)
      (interleaveBlocksDerivation earlyX AskOp.ask askArg lateR sendLateDerivation) :=
    validAt_of_abortEquiv _ _
      (Refinement.refl (interleaveDerivation findX AskOp.ask askArg findReply
        sendLateDerivation).toHasType)
  have fromBlocks : ValidAt false
      (interleaveBlocksDerivation noEarly AskOp.ask askArg lateRX sendInputFoundDerivation)
      (interleaveDerivation findX AskOp.ask askArg findReply sendEarlyDerivation) :=
    validAt_of_abortEquiv _ _ input_equiv.symm
  exact Interleave.Example.late_ne_early (Bool.BoolProofs.validAt_trans (pe := false)
    (Bool.BoolProofs.validAt_trans (pe := false) toBlocks h) fromBlocks)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks.Example.ExampleProofs
