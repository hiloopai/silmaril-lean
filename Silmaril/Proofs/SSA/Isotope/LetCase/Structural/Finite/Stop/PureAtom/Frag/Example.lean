module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag

/-! # Proofs for a payload-dependent key, as LetCase syntax -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice leftChoice)

theorem relay_effectful : ¬ IsPure (false : Bool) FgOp.relay := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := FgOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | relay => cases hf

/-- `tRelay j` is in the fragment: `look(a)` is a symbolic key over the
payload `a` of the enclosing case. -/
theorem frag_tRelay (j : Fin 3) (hj : c2.get j = .base ()) : Frag (false : Bool) oneAtom (tRelay j) :=
  .case FgOp.find (.var 0 () rfl : Symbol oneAtom (.base ())) find_trg rfl
    (.case FgOp.look (.var 0 () rfl : Symbol c1 (.base ())) look_trg rfl
      (.req FgOp.relay (.var j () hj) relay_effectful (.ret .unit trivial)) (.ret .unit trivial))
    (.ret .unit trivial)

theorem frag_t₃ : Frag (false : Bool) oneAtom t₃ := .beta .bv (frag_tRelay 0 rfl)

/-- **Completeness on the syntax.** -/
theorem complete₁₂ : AbortEquiv false Γ₀ oneAtom t₁ t₂ .unit ↔ ValidAt false d₁ d₂ :=
  FragProofs.frag_iff pureSum d₁ d₂ (frag_tRelay 0 rfl) (frag_tRelay 1 rfl)

/-- The body of `t₃` is typed over `x, y`. -/
theorem body_typed : HasType FgOp Γ₀ c1
    (.case (.op .find (.bv 0)) (.case (.op .look (.bv 0)) (.let₁ (.op .relay (.bv 0)) .unit) .unit) .unit)
    .unit :=
  .case (opDerivation find_trg (varDerivation (Φ := FgOp) (Δ := c1) 0 rfl)).toHasType
    (.case (opDerivation look_trg (varDerivation (Φ := FgOp) (Δ := c1.snoc (.base ())) 0 rfl)).toHasType
      (.let₁ (Derivation.op (f := FgOp.relay)
        (varDerivation (Φ := FgOp) (Δ := (c1.snoc (.base ())).snoc (.base ())) 0 rfl) :
          Derivation FgOp Γ₀ _ _ _).toHasType .unit) .unit) .unit

/-- **Beta.** `let y = x in …` is natively the program over `x`. -/
theorem t₃_equal : Equiv false Γ₀ oneAtom t₃ t₁ .unit := Equiv.letBeta .bv .bv body_typed

section Runs

abbrev five : CVal Unit FgOp (.base ()) := (Code.input 5 : Code FgOp)
abbrev nine : CVal Unit FgOp (.base ()) := (Code.input 9 : Code FgOp)

/-- `find(input 0) = inl (input 5)`, `look(input 5) = inl (input 9)`. -/
noncomputable def ch : Choice Unit FgOp :=
  pinChoice (pinChoice leftChoice FgOp.look (Code.input 5) (Sum.inl nine))
    FgOp.find (Code.input 0) (Sum.inl five)

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _

noncomputable def env : BoundEnv (CVal Unit FgOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit FgOp (.base ()))

theorem find_x : (choiceModel false ch).eval FgOp.find
    ((Free.ofSymbol (Φ := FgOp) (pe := false) (.var 0 () rfl : Symbol oneAtom (.base ()))).eval env) =
      pure (cast (congrArg (CVal Unit FgOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem look_a : (choiceModel false ch).eval FgOp.look
    ((Free.ofSymbol (Φ := FgOp) (pe := false) (.var 0 () rfl : Symbol c1 (.base ()))).eval
      (env.snoc five)) =
      pure (cast (congrArg (CVal Unit FgOp) look_trg.symm) (Sum.inl nine)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

private theorem pending_arg_inj {X : Type} {f : FgOp}
    {x y : CVal Unit FgOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit FgOp (instrTrg (τ := Ty Unit) f) → CObs Unit FgOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

private theorem run_tRelay (j : Fin 3) (hj : c2.get j = .base ()) :
    mrun (choiceModel false ch) (dRelay j hj) env =
      (pending FgOp.relay ((Free.ofSymbol (Φ := FgOp) (pe := false)
        (.var j () hj : Symbol c2 (.base ()))).eval ((env.snoc five).snoc nine)) >>= fun y =>
          mrun (choiceModel false ch) (Derivation.unit (Φ := FgOp) (Γ := Γ₀) (β := c2.snoc (.base ())))
            (((env.snoc five).snoc nine).snoc y)) :=
  ((SumPayloadProofs.mrun_query_inl find_trg _ _ _ env find_x).trans
    (SumPayloadProofs.mrun_query_inl look_trg _ _ _ _ look_a)).trans
      (ReplyQueryProofs.mrun_request relay_effectful (.var j () hj) _ _)

/-- **The payload-dependent request is observed.** Relaying the payload `c`
of `look(a)` is separated from relaying `a`. -/
theorem payload_separates : ¬ ValidAt false d₁ d₂ := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have run := (run_tRelay 0 rfl).symm.trans (run₀.trans (run_tRelay 1 rfl))
  have codes : (Code.input 9 : Code FgOp) = Code.input 5 := pending_arg_inj run
  cases codes

theorem payload_separates_native : ¬ AbortEquiv false Γ₀ oneAtom t₁ t₂ .unit :=
  fun hab => payload_separates (complete₁₂.mp hab)

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Example.ExampleProofs
