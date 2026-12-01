module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Example.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General.Example.ExampleProofs

open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Stop.Pure (ValidAt)
open Mixed.Example (ReplyOp)
open MixedProofs (request_cancel mem_pending op_crun)

/-- The pair slot holds the input atoms `0` and `1`. -/
private noncomputable abbrev ρ : BoundEnv (CVal Unit ReplyOp) pairCtx :=
  fun i => Fin.cases (motive := fun i => CVal Unit ReplyOp (pairCtx.get i))
    ((Code.input 0, Code.input 1) : CVal Unit ReplyOp (.product (.base ()) (.base ())))
    (fun j => j.elim0) i

private theorem split_run (v : Value) :
    crun false (splitAskDerivation v) ρ =
      crun false (askBodyDerivation v) ((ρ.snoc (show CVal Unit ReplyOp (.base ()) from
        Code.input 0)).snoc (show CVal Unit ReplyOp (.base ()) from Code.input 1)) :=
  pure_bind _ _

private theorem send_run (σ : BoundEnv (CVal Unit ReplyOp) askCtx) (v : Value) :
    crun false (.op (f := ReplyOp.send) v.derivation) σ = pending ReplyOp.send (v.eval σ) :=
  op_crun (pe := false) (f := ReplyOp.send)
    (show ¬ IsPure (false : Bool) ReplyOp.send from fun h => by cases h) v σ

/-- At the pair context, sending `succ` of the reply differs from sending
`succ` of the second component. -/
public theorem reply_ne_second :
    ¬ ValidAt false (splitAskDerivation succReply) (splitAskDerivation succSecond) := by
  intro h
  have runs := PureAtomProofs.crun_of_validAt
    (SplitProofs.pureProduct_of_atomic Mixed.Example.pureAtomic) h ρ
  rw [split_run, split_run] at runs
  have conts := request_cancel (pe := false) (f := ReplyOp.ask)
    (show ¬ IsPure (false : Bool) ReplyOp.ask from fun h => by cases h)
    (a := (Free.unit : Free ReplyOp false splitCtx .unit)) runs
    (show CVal Unit ReplyOp (.base ()) from Code.input 2)
  let σ : BoundEnv (CVal Unit ReplyOp) askCtx :=
    ((ρ.snoc (show CVal Unit ReplyOp (.base ()) from Code.input 0)).snoc
      (show CVal Unit ReplyOp (.base ()) from Code.input 1)).snoc
      (show CVal Unit ReplyOp (.base ()) from Code.input 2)
  have sends : pending ReplyOp.send (succReply.eval σ) = pending ReplyOp.send (succSecond.eval σ) :=
    (send_run σ succReply).symm.trans (conts.trans (send_run σ succSecond))
  have mine := (mem_pending (f := ReplyOp.send) (x := succReply.eval σ)
    (r := .error ⟨ReplyOp.send, succReply.eval σ⟩) (w := 1)).mpr (.inl ⟨rfl, rfl⟩)
  rw [sends] at mine
  rcases mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · obtain ⟨_, args⟩ := CCall.mk.inj (Except.error.inj hc)
    have codes : (Code.app ReplyOp.succ (Code.input 2) : Code ReplyOp) =
        Code.app ReplyOp.succ (Code.input 1) := eq_of_heq args
    simp at codes
  · cases hc

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.General.Example.ExampleProofs
