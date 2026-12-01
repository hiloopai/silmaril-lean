module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload

/-! # Proofs for the atom-payload lookup example -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := PayOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | send => cases hf

theorem find_pure : IsPure (false : Bool) PayOp.find := rfl

theorem send_effectful : ¬ IsPure (false : Bool) PayOp.send := fun h => by cases h

theorem sendSlot_prodCalls (j : Fin 2) : ProdCalls (α := Unit) false (sendSlot j) :=
  ⟨fun h => absurd h send_effectful, trivial⟩

private theorem send_run (ch : Choice Unit PayOp) (σ : BoundEnv (CVal Unit PayOp) found)
    (j : Fin 2) (hj : found.get j = .base ()) :
    mrun (choiceModel false ch) (sendSlotDerivation j hj) σ =
      pending (α := Unit) PayOp.send (cast (congrArg (CVal Unit PayOp) hj) (σ j)) := by
  change (mrun _ (varDerivation j hj) σ >>= (choiceModel false ch).eval PayOp.send) = _
  rw [SumPayloadProofs.mrun_var j hj σ]
  erw [pure_bind]
  exact SumPayloadProofs.eval_choice_effectful send_effectful _

private theorem pending_inj {f : PayOp} {x y : CVal Unit PayOp (instrSrc (τ := Ty Unit) f)}
    (h : pending (α := Unit) f x = pending f y) : x = y := by
  have mine := (MixedProofs.mem_pending (f := f) (x := x) (r := .error ⟨f, x⟩) (w := 1)).mpr
    (.inl ⟨rfl, rfl⟩)
  rw [h] at mine
  rcases MixedProofs.mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · exact eq_of_heq (CCall.mk.inj (Except.error.inj hc)).2
  · cases hc

/-- Sending the payload and sending the input are separated: a choice model
may answer `find (input 0)` with the payload `input 1`. -/
theorem payload_ne_input :
    ¬ ValidAt false (lookupSendDerivation 0 rfl) (lookupSendDerivation 1 rfl) := by
  intro h
  obtain ⟨left, _⟩ := SumPayloadProofs.branches_of_validAt pureSum find_pure find_trg input h
  let ρ : BoundEnv (CVal Unit PayOp) oneAtom :=
    BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit PayOp (.base ()))
  obtain ⟨ch, run⟩ := left ρ (Code.input 1 : CVal Unit PayOp (.base ()))
  have logs := (send_run ch _ 0 rfl).symm.trans (run.trans (send_run ch _ 1 rfl))
  have codes : (Code.input 1 : Code PayOp) = Code.input 0 := pending_inj logs
  cases codes

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumPayload.Example.ExampleProofs
