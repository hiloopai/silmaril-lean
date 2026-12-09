module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Sum.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag

/-! # Proofs for a request with a sum reply -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Sum.SumProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice leftChoice)

theorem poll_eff : ¬ IsPure (false : Bool) SmOp.poll := fun h => by cases h
theorem stop_eff : ¬ IsPure (false : Bool) SmOp.stop := fun h => by cases h
theorem send_eff : ¬ IsPure (false : Bool) SmOp.send := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := SmOp) false := by
  intro f hf
  cases f with
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | poll => cases hf
  | stop => cases hf
  | send => cases hf

section Syntax

theorem frag_send {n : Nat} {Γ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Γ.get j = .base ()) :
    Frag (false : Bool) Γ (sendT j) :=
  .req SmOp.send (.var j () hj) send_eff (.ret .unit trivial)

theorem frag_left (j : Fin 3) (hj : (c1.snoc (.base ())).get j = .base ()) :
    Frag (false : Bool) c1 (left j) :=
  .case SmOp.look (.var 0 () rfl : Symbol c1 (.base ())) look_trg rfl (frag_send j hj) (.ret .unit trivial)

/-- `t` is in the fragment by `sumReq`. -/
theorem frag_t : Frag (false : Bool) oneAtom t :=
  .sumReq SmOp.poll (.var 0 () rfl : Symbol oneAtom (.base ())) poll_trg poll_eff (frag_left 1 rfl)
    (frag_send 0 rfl)

/-- `tReq` is in the fragment by `reqCase`. -/
theorem frag_tReq : Frag (false : Bool) oneAtom tReq :=
  .reqCase SmOp.poll (.var 0 () rfl : Symbol oneAtom (.base ())) poll_trg poll_eff (frag_left 1 rfl)
    (frag_send 0 rfl)

theorem frag_tL : Frag (false : Bool) oneAtom tL :=
  .sumReq SmOp.poll (.var 0 () rfl : Symbol oneAtom (.base ())) poll_trg poll_eff (frag_left 2 rfl)
    (frag_send 0 rfl)

theorem frag_tR : Frag (false : Bool) oneAtom tR :=
  .sumReq SmOp.poll (.var 0 () rfl : Symbol oneAtom (.base ())) poll_trg poll_eff (frag_left 1 rfl)
    (frag_send 1 rfl)

/-- The bound computation inspects the reply and returns either payload. -/
theorem comp_bound : Comp (false : Bool) oneAtom (.base ()) bound :=
  .sumReq SmOp.poll (.var 0 () rfl : Symbol oneAtom (.base ())) poll_trg poll_eff
    (.ret (.var 0 () rfl : Symbol c1 (.base ()))) (.ret (.var 0 () rfl : Symbol c1 (.base ())))

theorem frag_tBind : Frag (false : Bool) oneAtom tBind := .bind comp_bound (frag_send 0 rfl)

theorem frag_s : Frag (false : Bool) oneAtom s :=
  .sumReq SmOp.stop (.var 0 () rfl : Symbol oneAtom (.base ())) stop_trg stop_eff (frag_send 0 rfl)
    (frag_send 1 rfl)

theorem frag_s' : Frag (false : Bool) oneAtom s' :=
  .sumReq SmOp.stop (.var 0 () rfl : Symbol oneAtom (.base ())) stop_trg stop_eff (frag_send 0 rfl)
    (.ret .unit trivial)

theorem frag_sNo : Frag (false : Bool) oneAtom sNo := frag_send 0 rfl

theorem frag_retWhole : Frag (false : Bool) oneAtom retWhole :=
  .req SmOp.poll (.var 0 () rfl : Symbol oneAtom (.base ())) poll_eff (.ret .bv trivial)

theorem frag_retSplit : Frag (false : Bool) oneAtom retSplit :=
  .sumReq SmOp.poll (.var 0 () rfl : Symbol oneAtom (.base ())) poll_trg poll_eff
    (.ret (.inl .bv) trivial) (.ret (.inr .bv) trivial)

end Syntax

section Native

/-- **Another spelling.** Binding the reply whole and inspecting it is the
sum request (`bindCase`). -/
theorem split_equal : Equiv false Γ₀ oneAtom t tReq .unit :=
  Equiv.bindCase dPoll.toHasType (dLeft 1 rfl).toHasType (dSend 0 rfl).toHasType

/-- **The bound spelling.** The sum request is pulled out of the bound
computation (`bindLetCase`), and each returned payload is substituted. -/
theorem bind_equal : Equiv false Γ₀ oneAtom tBind nBind .unit := by
  have hb : HasType SmOp Γ₀ c1 (.bv 0) (.base ()) := (varDerivation (Φ := SmOp) (Δ := c1) 0 rfl).toHasType
  have hd := (dSend (Γ := oneAtom.snoc (.base ())) 0 rfl).toHasType
  have E1 := Equiv.bindLetCase (pureEff := false) dPoll.toHasType hb hb hd
  have Eb := Equiv.letBeta (pureEff := false) .bv hb (dSend (Γ := c1.snoc (.base ())) 0 rfl).toHasType
  exact E1.trans (Equiv.case (.refl dPoll.toHasType) Eb Eb)

/-- **The whole reply is its inspection rebuilt** (`letEta`, `caseEta`). -/
theorem whole_equal : Equiv false Γ₀ oneAtom retWhole retSplit sumTy :=
  (Equiv.letEta dPoll.toHasType).trans (Equiv.caseEta dPoll.toHasType).symm

/-- **An empty summand collapses only its own continuation.** -/
theorem empty_equal : AbortEquiv false Γ₀ oneAtom s s' .unit :=
  ControlTreeProofs.sum_congr (.var 0 () rfl : Symbol oneAtom (.base ())) stop_trg
    (Refinement.refl (dSend 0 rfl).toHasType)
    (DeadReplyProofs.dead_collapse (fun ρ => nomatch (ρ 0 : CVal Unit SmOp .empty)) (dSend 1 rfl) .unit)

end Native

section Runs

abbrev five : CVal Unit SmOp (.base ()) := (Code.input 5 : Code SmOp)
abbrev seven : CVal Unit SmOp (.base ()) := (Code.input 7 : Code SmOp)
abbrev nine : CVal Unit SmOp (.base ()) := (Code.input 9 : Code SmOp)

/-- `look(input 5) = inl (input 9)`. -/
noncomputable def ch : Choice Unit SmOp := pinChoice leftChoice SmOp.look (Code.input 5) (Sum.inl nine)

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _

noncomputable def env : BoundEnv (CVal Unit SmOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit SmOp (.base ()))

theorem look_a : (choiceModel false ch).eval SmOp.look
    ((Free.ofSymbol (Φ := SmOp) (pe := false) (.var 0 () rfl : Symbol c1 (.base ()))).eval
      (env.snoc five)) =
      pure (cast (congrArg (CVal Unit SmOp) look_trg.symm) (Sum.inl nine)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

private theorem pending_arg_inj {X : Type} {f : SmOp}
    {x y : CVal Unit SmOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit SmOp (instrTrg (τ := Ty Unit) f) → CObs Unit SmOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

/-- At the tagged reply `inl (input 5)`, `look(a)` answers `inl`, and slot
`j` is sent. -/
private theorem run_left (j : Fin 3) (hj : (c1.snoc (.base ())).get j = .base ()) :
    mrun (choiceModel false ch) (dLeft j hj) (env.snoc five) =
      (pending SmOp.send ((Free.ofSymbol (Φ := SmOp) (pe := false)
        (.var j () hj : Symbol (c1.snoc (.base ())) (.base ()))).eval ((env.snoc five).snoc nine)) >>=
          fun y => mrun (choiceModel false ch)
            (Derivation.unit (Φ := SmOp) (Γ := Γ₀) (β := (c1.snoc (.base ())).snoc .unit))
            (((env.snoc five).snoc nine).snoc y)) :=
  (SumPayloadProofs.mrun_query_inl look_trg _ _ _ (env.snoc five) look_a).trans
    (ReplyQueryProofs.mrun_request send_eff (.var j () hj) _ _)

/-- **Left tag.** Sending `x` instead of the left payload separates, at the
reply `inl (input 5)` with `look(input 5) = inl`. -/
theorem left_separates : ¬ ValidAt false dT dTL := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have hl := ControlTreeProofs.sum_left poll_eff (.var 0 () rfl : Symbol oneAtom (.base ())) poll_trg
    (dLeft 1 rfl) (dLeft 2 rfl) (dSend 0 rfl) (dSend 0 rfl) (env.snoc five) run₀
  have run := (run_left 1 rfl).symm.trans (hl.trans (run_left 2 rfl))
  have codes : (Code.input 5 : Code SmOp) = Code.input 0 := pending_arg_inj run
  cases codes

/-- **Right tag.** Sending `x` instead of the right payload separates, at
the reply `inr (input 7)`. -/
theorem right_separates : ¬ ValidAt false dT dTR := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have hr := ControlTreeProofs.sum_right poll_eff (.var 0 () rfl : Symbol oneAtom (.base ())) poll_trg
    (dLeft 1 rfl) (dLeft 1 rfl) (dSend 0 rfl) (dSend 1 rfl) (env.snoc seven) run₀
  have run := (ReplyQueryProofs.mrun_request send_eff (.var 0 () rfl : Symbol c1 (.base ())) _ _).symm.trans
    (hr.trans (ReplyQueryProofs.mrun_request send_eff (.var 1 () rfl : Symbol c1 (.base ())) _ _))
  have codes : (Code.input 7 : Code SmOp) = Code.input 0 := pending_arg_inj run
  cases codes

/-- **The request is observed although a summand is empty.** Dropping
`stop(x)` separates: one program sends `stop` first, the other `send`. -/
theorem request_observed : ¬ ValidAt false dS dSNo := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have run := (ControlTreeProofs.mrun_sum stop_eff (.var 0 () rfl : Symbol oneAtom (.base ())) stop_trg
    (dSend 0 rfl) (dSend 1 rfl) env).symm.trans
      (run₀.trans (ReplyQueryProofs.mrun_request send_eff (.var 0 () rfl : Symbol oneAtom (.base ())) _ env))
  obtain ⟨hg, -⟩ := ClosureProofs.heads run
  cases hg

theorem left_separates_native : ¬ AbortEquiv false Γ₀ oneAtom t tL .unit :=
  fun hab => left_separates (validAt_of_abortEquiv dT dTL hab)

theorem right_separates_native : ¬ AbortEquiv false Γ₀ oneAtom t tR .unit :=
  fun hab => right_separates (validAt_of_abortEquiv dT dTR hab)

theorem request_observed_native : ¬ AbortEquiv false Γ₀ oneAtom s sNo .unit :=
  fun hab => request_observed (validAt_of_abortEquiv dS dSNo hab)

end Runs

/-- **Completeness on the syntax.** -/
theorem complete_t {u : Tm Empty SmOp 1} (du : Derivation SmOp Γ₀ oneAtom u .unit)
    (hu : Frag (false : Bool) oneAtom u) :
    AbortEquiv false Γ₀ oneAtom t u .unit ↔ ValidAt false dT du :=
  FragProofs.frag_iff pureSum dT du frag_t hu

theorem complete_s {u : Tm Empty SmOp 1} (du : Derivation SmOp Γ₀ oneAtom u .unit)
    (hu : Frag (false : Bool) oneAtom u) :
    AbortEquiv false Γ₀ oneAtom s u .unit ↔ ValidAt false dS du :=
  FragProofs.frag_iff pureSum dS du frag_s hu

theorem complete_ret {u : Tm Empty SmOp 1} (du : Derivation SmOp Γ₀ oneAtom u sumTy)
    (hu : Frag (false : Bool) oneAtom u) :
    AbortEquiv false Γ₀ oneAtom retWhole u sumTy ↔ ValidAt false dRetWhole du :=
  FragProofs.frag_iff pureSum dRetWhole du frag_retWhole hu

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Sum.SumProofs
