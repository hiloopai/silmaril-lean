module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine

/-! # Proofs for different terminal spines after a lookup -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation HasType Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)
open SumPayloadProofs (pinChoice leftChoice)

theorem find_pure : IsPure (false : Bool) PingOp.find := rfl
theorem ping_effectful : ¬ IsPure (false : Bool) PingOp.ping := fun h => by cases h
theorem send_effectful : ¬ IsPure (false : Bool) PingOp.send := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := PingOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | ping => cases hf
  | send => cases hf

theorem keysOK : tree.KeysOK false .root := ⟨find_pure, by simp [TreePath.keys], trivial, trivial⟩

theorem sendSpine_ok {n : Nat} {Δ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Δ.get j = .base ()) :
    (sendSpine j hj).Effectful (false : Bool) := ⟨send_effectful, trivial⟩

theorem withUnit_ok {n : Nat} {Δ : BoundCtx (Ty Unit) n} {sp : Spine PingOp Δ}
    (h : sp.Effectful (false : Bool)) : (withUnit sp).OK (false : Bool) := ⟨h, .unit, trivial⟩

theorem fill_ok {L : SpineLeaf PingOp payloadCtx .unit} (hL : L.OK (false : Bool)) :
    tree.SpineOK false (fill L) := ⟨hL, withUnit_ok trivial⟩

theorem pingThenA_ok : pingThenA.OK (false : Bool) :=
  withUnit_ok ⟨ping_effectful, sendSpine_ok _ _⟩

theorem pingThenX_ok : pingThenX.OK (false : Bool) :=
  withUnit_ok ⟨ping_effectful, send_effectful, sendSpine_ok _ _⟩

theorem sendInput_ok : sendInput.OK (false : Bool) := withUnit_ok (sendSpine_ok _ _)

theorem sendPayload_ok : sendPayload.OK (false : Bool) := withUnit_ok (sendSpine_ok _ _)

/-- **Dead suffixes coincide.** After `ping(a)`, which never replies, the
two different suffixes collapse natively. -/
theorem dead_coincide :
    AbortEquiv false Γ₀ oneAtom (tree.spineTerm (fill pingThenA)) (tree.spineTerm (fill pingThenX))
      .unit := by
  have te : HasType PingOp Γ₀ oneAtom (.op .find (.bv 0)) (.coprod (.base ()) .unit) :=
    (opDerivation find_trg (varDerivation (Φ := PingOp) (Δ := oneAtom) 0 rfl)).toHasType
  have dead : ∀ _ : BoundEnv (CVal Unit PingOp) pingCtx, False := fun ρ => by
    have e : CVal Unit PingOp Ty.empty := ρ 0
    cases e
  have tail := DeadReplyProofs.dead_collapse (pe := (false : Bool)) dead
    ((sendSpine (Δ := pingCtx) 1 rfl).requestsDerivation (Derivation.unit (Φ := PingOp)))
    ((Spine.step PingOp.send (.var 2 () rfl) (sendSpine (Δ := pingCtx.snoc .unit) 3 rfl)
      ).requestsDerivation (Derivation.unit (Φ := PingOp)))
  have inner : AbortEquiv false Γ₀ payloadCtx pingThenA.term pingThenX.term .unit :=
    ReplyQueryProofs.request_congr (g := PingOp.ping) (.var 0 () rfl : Symbol payloadCtx (.base ()))
      (k := (sendSpine (Δ := pingCtx) 1 rfl).requests .unit)
      (l := (Spine.step PingOp.send (.var 2 () rfl) (sendSpine (Δ := pingCtx.snoc .unit) 3 rfl)
        ).requests .unit) tail
  exact Refinement.case (Refinement.refl te) inner (Refinement.refl .unit)

section Runs

/-- `find(input 0) = inl (input 5)`. -/
noncomputable def ch : Choice Unit PingOp :=
  pinChoice leftChoice PingOp.find (Code.input 0) (Sum.inl (Code.input 5 : Code PingOp))

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _

abbrev five : CVal Unit PingOp (.base ()) := (Code.input 5 : Code PingOp)

noncomputable def env : BoundEnv (CVal Unit PingOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit PingOp (.base ()))

theorem outer_run : (choiceModel false ch).eval PingOp.find
    ((Free.ofSymbol (Φ := PingOp) (pe := false) (.var 0 () rfl : Symbol oneAtom (.base ()))).eval
      env) = pure (cast (congrArg (CVal Unit PingOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum find_pure id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

private theorem tree_run (L : SpineLeaf PingOp payloadCtx .unit) :
    mrun (choiceModel false ch) (tree.spineDerivation (fill L)) env =
      mrun (choiceModel false ch) L.derivation (env.snoc five) :=
  SumPayloadProofs.mrun_query_inl find_trg _ _ _ env outer_run

private theorem pending_arg_inj {X : Type} {f : PingOp}
    {x y : CVal Unit PingOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit PingOp (instrTrg (τ := Ty Unit) f) → CObs Unit PingOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

/-- **A reachable argument separates.** Sending the input `x` after the
lookup is separated from sending its payload `a`. -/
theorem input_ne_payload :
    ¬ ValidAt false (tree.spineDerivation (fill sendInput))
      (tree.spineDerivation (fill sendPayload)) := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have run := (tree_run sendInput).symm.trans (run₀.trans (tree_run sendPayload))
  have req := fun (j : Fin 2) (hj : payloadCtx.get j = .base ()) =>
    ReplyQueryProofs.mrun_request (ch := ch) send_effectful (Δ := payloadCtx) (.var j () hj)
      (Derivation.unit (Φ := PingOp) (Γ := Γ₀) (β := payloadCtx.snoc .unit)) (env.snoc five)
  have heq := (req 1 rfl).symm.trans (run.trans (req 0 rfl))
  have hx := pending_arg_inj heq
  have codes : (Code.input 0 : Code PingOp) = Code.input 5 := hx
  cases codes

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine.Example.ExampleProofs
