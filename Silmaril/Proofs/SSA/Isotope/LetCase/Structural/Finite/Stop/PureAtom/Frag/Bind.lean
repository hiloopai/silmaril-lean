module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Bind.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag

/-! # Proofs for a let-bound case with a request -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Bind.BindProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice leftChoice)

theorem relay_effectful : ¬ IsPure (false : Bool) BdOp.relay := fun h => by cases h
theorem send_effectful : ¬ IsPure (false : Bool) BdOp.send := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := BdOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | relay => cases hf
  | send => cases hf

/-- The bound computation is a `Comp`: a case, a request, symbolic returns. -/
theorem comp_bound : Comp (false : Bool) oneAtom (.base ()) bound :=
  .case BdOp.find (.var 0 () rfl : Symbol oneAtom (.base ())) find_trg rfl
    (.req BdOp.relay (.var 0 () rfl : Symbol c1 (.base ())) relay_effectful
      (.ret (.var 0 () rfl : Symbol c2 (.base ()))))
    (.ret (.var 1 () rfl : Symbol (oneAtom.snoc .unit) (.base ())))

theorem frag_send {m : Nat} {Θ : BoundCtx (Ty Unit) m} (j : Fin m) (hj : Θ.get j = .base ()) :
    Frag (false : Bool) Θ (sendT j) :=
  .req BdOp.send (.var j () hj) send_effectful (.ret .unit trivial)

/-- **`t` is in the fragment, by `bind`.** -/
theorem frag_t : Frag (false : Bool) oneAtom t := .bind comp_bound (frag_send 0 rfl)

theorem frag_nSend (j : Fin 3) (hj : c2.get j = .base ()) : Frag (false : Bool) oneAtom (nSend j) :=
  .case BdOp.find (.var 0 () rfl : Symbol oneAtom (.base ())) find_trg rfl
    (.req BdOp.relay (.var 0 () rfl : Symbol c1 (.base ())) relay_effectful (frag_send j hj))
    (frag_send 1 rfl)

theorem frag_nOrd : Frag (false : Bool) oneAtom nOrd :=
  .case BdOp.find (.var 0 () rfl : Symbol oneAtom (.base ())) find_trg rfl
    (.req BdOp.send (.var 0 () rfl : Symbol c1 (.base ())) send_effectful
      (.req BdOp.relay (.var 1 () rfl : Symbol (c1.snoc .unit) (.base ())) relay_effectful
        (.ret .unit trivial)))
    (frag_send 1 rfl)

/-- A statically built injection, by `caseInl` and beta. -/
theorem frag_tInl : Frag (false : Bool) oneAtom tInl := .caseInl (.beta .bv (frag_send 0 rfl))

/-- A pair literal, by `pairLet` and beta. -/
theorem frag_tPair : Frag (false : Bool) oneAtom tPair := .pairLet (.beta .bv (.beta .bv (frag_send 0 rfl)))

section Typing

variable {m : Nat}

theorem tfind (Γ : BoundCtx (Ty Unit) m) (j : Fin m) (hj : Γ.get j = .base ()) :
    HasType BdOp Γ₀ Γ (.op .find (.bv j)) ansTy :=
  (opDerivation find_trg (varDerivation (Φ := BdOp) (Δ := Γ) j hj)).toHasType

theorem trelay (Γ : BoundCtx (Ty Unit) m) (j : Fin m) (hj : Γ.get j = .base ()) :
    HasType BdOp Γ₀ Γ (.op .relay (.bv j)) (.base ()) :=
  (Derivation.op (f := BdOp.relay) (varDerivation (Φ := BdOp) (Δ := Γ) j hj) :
    Derivation BdOp Γ₀ Γ _ _).toHasType

theorem tsend (Γ : BoundCtx (Ty Unit) m) (j : Fin m) (hj : Γ.get j = .base ()) :
    HasType BdOp Γ₀ Γ (sendT j) .unit :=
  .let₁ (Derivation.op (f := BdOp.send) (varDerivation (Φ := BdOp) (Δ := Γ) j hj) :
    Derivation BdOp Γ₀ Γ _ _).toHasType .unit

end Typing

theorem bound_typed : HasType BdOp Γ₀ oneAtom bound (.base ()) :=
  .case (tfind _ 0 rfl) (.let₁ (trelay c1 0 rfl) .bv) .bv

theorem t_typed : HasType BdOp Γ₀ oneAtom t .unit := .let₁ bound_typed (tsend _ 0 rfl)

/-- **Completeness on `t`, without supplying a normal form.** -/
theorem complete_t {u : Tm Empty BdOp 1} (du : Derivation BdOp Γ₀ oneAtom u .unit)
    (hu : Frag (false : Bool) oneAtom u) :
    AbortEquiv false Γ₀ oneAtom t u .unit ↔ ValidAt false dT du :=
  FragProofs.frag_iff pureSum dT du frag_t hu

/-- **The selected branch and request order.** `t` is natively its normal
form: on `inl a`, relay `a` then send the reply; on `inr`, send `x`. -/
theorem t_equal : Equiv false Γ₀ oneAtom t n .unit := by
  have hk := tsend (oneAtom.snoc (.base ())) 0 rfl
  have hl : HasType BdOp Γ₀ c1 (.let₁ (.op .relay (.bv 0)) (.bv 0)) (.base ()) :=
    .let₁ (trelay c1 0 rfl) (.bv : HasType BdOp Γ₀ c2 (.bv 0) (.base ()))
  have E1 := Equiv.bindLetCase (pureEff := (false : Bool)) (tfind oneAtom 0 rfl) hl
    (.bv : HasType BdOp Γ₀ (oneAtom.snoc .unit) (.bv 1) (.base ())) hk
  have EL := (Equiv.bindLet (pureEff := (false : Bool)) (trelay c1 0 rfl)
      (.bv : HasType BdOp Γ₀ c2 (.bv 0) (.base ())) (hk.underBinder (X := .base ()))).trans
    (Equiv.let₁ (.refl (trelay c1 0 rfl)) (Equiv.letBeta .bv .bv
      ((hk.underBinder (X := .base ())).underBinder (X := .base ()))))
  have ER := Equiv.letBeta (pureEff := (false : Bool)) .bv
    (.bv : HasType BdOp Γ₀ (oneAtom.snoc .unit) (.bv 1) (.base ())) (hk.underBinder (X := .unit))
  exact E1.trans (Equiv.case (.refl (tfind oneAtom 0 rfl)) EL ER)

theorem t_valid : ValidAt false dT dN := validAt_of_abortEquiv _ _ (.equiv t_equal)

section Runs

abbrev five : CVal Unit BdOp (.base ()) := (Code.input 5 : Code BdOp)
abbrev seven : CVal Unit BdOp (.base ()) := (Code.input 7 : Code BdOp)

/-- `find(input 0) = inl (input 5)`. -/
noncomputable def ch : Choice Unit BdOp := pinChoice leftChoice BdOp.find (Code.input 0) (Sum.inl five)

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _

noncomputable def env : BoundEnv (CVal Unit BdOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit BdOp (.base ()))

theorem find_x : (choiceModel false ch).eval BdOp.find
    ((Free.ofSymbol (Φ := BdOp) (pe := false) (.var 0 () rfl : Symbol oneAtom (.base ()))).eval env) =
      pure (cast (congrArg (CVal Unit BdOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

private theorem pending_inj {X : Type} {f g : BdOp}
    {x : CVal Unit BdOp (instrSrc (τ := Ty Unit) f)} {y : CVal Unit BdOp (instrSrc (τ := Ty Unit) g)}
    {k : CVal Unit BdOp (instrTrg (τ := Ty Unit) f) → CObs Unit BdOp X}
    {l : CVal Unit BdOp (instrTrg (τ := Ty Unit) g) → CObs Unit BdOp X}
    (h : (pending f x >>= k) = (pending g y >>= l)) : f = g ∧ HEq x y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact CCall.mk.inj (Except.error.inj mine)

private theorem run_nSend (j : Fin 3) (hj : c2.get j = .base ()) :
    mrun (choiceModel false ch) (dSend j hj) env =
      (pending BdOp.relay five >>= fun y =>
        mrun (choiceModel false ch)
          (.let₁ (.op (f := BdOp.send) (varDerivation (Φ := BdOp) (Δ := c2) j hj)) .unit)
          ((env.snoc five).snoc y)) :=
  (SumPayloadProofs.mrun_query_inl find_trg _ _ _ env find_x).trans
    (ReplyQueryProofs.mrun_request relay_effectful (.var 0 () rfl : Symbol c1 (.base ())) _ _)

private theorem run_nOrd :
    mrun (choiceModel false ch) dOrd env =
      (pending BdOp.send five >>= fun y =>
        mrun (choiceModel false ch)
          (.let₁ (.op (f := BdOp.relay) (varDerivation (Φ := BdOp) (Δ := c1.snoc .unit) 1 rfl)) .unit)
          ((env.snoc five).snoc y)) :=
  (SumPayloadProofs.mrun_query_inl find_trg _ _ _ env find_x).trans
    (ReplyQueryProofs.mrun_request send_effectful (.var 0 () rfl : Symbol c1 (.base ())) _ _)

/-- **A wrong argument separates.** Sending `a` instead of the reply `r`. -/
theorem arg_separates : ¬ ValidAt false dN dArg := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have run₁ := ReplyQueryProofs.pending_cancel
    ((run_nSend 0 rfl).symm.trans (run₀.trans (run_nSend 1 rfl))) seven
  have run₂ := (ReplyQueryProofs.mrun_request send_effectful (.var 0 () rfl : Symbol c2 (.base ()))
      (Derivation.unit (Φ := BdOp) (Γ := Γ₀) (β := c2.snoc .unit)) ((env.snoc five).snoc seven)).symm.trans
    (run₁.trans (ReplyQueryProofs.mrun_request send_effectful (.var 1 () rfl : Symbol c2 (.base ()))
      (Derivation.unit (Φ := BdOp) (Γ := Γ₀) (β := c2.snoc .unit)) ((env.snoc five).snoc seven)))
  have codes : (Code.input 7 : Code BdOp) = Code.input 5 := eq_of_heq (pending_inj run₂).2
  cases codes

/-- **A wrong order separates.** Sending `a` before relaying it. -/
theorem order_separates : ¬ ValidAt false dN dOrd := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have ops := (pending_inj ((run_nSend 0 rfl).symm.trans (run₀.trans run_nOrd))).1
  cases ops

/-- The original `t` is separated from both wrong programs. -/
theorem t_arg_separates : ¬ ValidAt false dT dArg := fun h =>
  arg_separates (Bool.BoolProofs.validAt_trans
    (validAt_of_abortEquiv dN dT (.equiv t_equal.symm)) h)

theorem t_order_separates : ¬ ValidAt false dT dOrd := fun h =>
  order_separates (Bool.BoolProofs.validAt_trans
    (validAt_of_abortEquiv dN dT (.equiv t_equal.symm)) h)

theorem t_arg_separates_native : ¬ AbortEquiv false Γ₀ oneAtom t nArg .unit :=
  fun hab => t_arg_separates ((complete_t dArg (frag_nSend 1 rfl)).mp hab)

theorem t_order_separates_native : ¬ AbortEquiv false Γ₀ oneAtom t nOrd .unit :=
  fun hab => t_order_separates ((complete_t dOrd frag_nOrd).mp hab)

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Bind.BindProofs
