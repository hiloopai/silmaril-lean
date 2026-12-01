module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Reflection

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Example.ExampleProofs

open LocallyNameless (AbortEquiv Equiv Refinement)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Stop.Pure (ValidAt)
open MixedProofs (request_cancel mem_pending eval_injective_of codeEnv_separated codeEnv_bounded
  Shape.cfreshEnv Shape.cfreshEnv_separated)

public theorem pureAtomic : PureAtomic (α := Unit) (Φ := ReplyOp) false := by
  intro f hf
  cases f <;> first | exact ⟨(), rfl⟩ | cases hf

public theorem oneAtom_atomic : Atomic oneAtom := fun i => ⟨(), by fin_cases i; rfl⟩

/-- Binding `succ` of the reply and sending it replays natively. -/
public theorem askBindSend_abortEquiv :
    AbortEquiv false Γ₀ oneAtom askBindSend (askThen succReply) .unit :=
  .let₁ (Refinement.refl (.op .unit))
    (.equiv (Equiv.letBeta (.op rfl .bv) (.op (varDerivation (Φ := ReplyOp) 0 rfl).toHasType)
      (.op (varDerivation (Φ := ReplyOp) (Δ := replyCtx.snoc (.base ())) 0 rfl).toHasType)))

private theorem send_run (ρ : BoundEnv (CVal Unit ReplyOp) replyCtx) (v : Value) :
    crun false (.op (f := ReplyOp.send) v.derivation) ρ = pending ReplyOp.send (v.eval ρ) :=
  MixedProofs.op_crun (pe := false) (f := ReplyOp.send)
    (show ¬ IsPure (false : Bool) ReplyOp.send from fun h => by cases h) v ρ

/-- Sending `succ` of the reply differs from sending `succ` of the original
input: the reply receives a fresh input tag. -/
public theorem reply_ne_input :
    ¬ ValidAt false (askThenDerivation succReply) (askThenDerivation succInput) := by
  intro h
  let ρ := codeEnv (Φ := ReplyOp) oneAtom_atomic
  let ρ' := Shape.cfreshEnv (Shape.atom ()) ρ 1
  have runs := PureAtomProofs.crun_of_validAt (SplitProofs.pureProduct_of_atomic pureAtomic) h ρ
  have conts := request_cancel (pe := false) (f := ReplyOp.ask)
    (show ¬ IsPure (false : Bool) ReplyOp.ask from fun h => by cases h)
    (a := (Free.unit : Free ReplyOp false oneAtom .unit)) runs
    (show CVal Unit ReplyOp (.base ()) from Code.input 1)
  have eq : pending ReplyOp.send (succReply.eval ρ') = pending ReplyOp.send (succInput.eval ρ') :=
    (send_run ρ' _).symm.trans (conts.trans (send_run ρ' _))
  obtain ⟨sep, bnd⟩ := Shape.cfreshEnv_separated (Shape.atom ()) (codeEnv_separated oneAtom_atomic)
    (codeEnv_bounded oneAtom_atomic)
  have mine := (mem_pending (f := ReplyOp.send) (x := succReply.eval ρ')
    (r := .error ⟨ReplyOp.send, succReply.eval ρ'⟩) (w := 1)).mpr (.inl ⟨rfl, rfl⟩)
  rw [eq] at mine
  rcases mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · obtain ⟨_, args⟩ := CCall.mk.inj (Except.error.inj hc)
    have same := congrArg (fun v : Value => v.term (Φ := ReplyOp))
      (eval_injective_of sep bnd (eq_of_heq args))
    simp [succReply, succInput, Free.term, projTerm] at same
  · cases hc

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Example.ExampleProofs
