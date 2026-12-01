module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery

/-! # Proofs for looking up a reply -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)
open SumPayloadProofs (pinChoice leftChoice)

theorem pureSum : PureSum (α := Unit) (Φ := AskOp) false := by
  intro f hf
  cases f with
  | ask => cases hf
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | send => cases hf

theorem ask_effectful : ¬ IsPure (false : Bool) AskOp.ask := fun h => by cases h
theorem send_effectful : ¬ IsPure (false : Bool) AskOp.send := fun h => by cases h
theorem find_pure : IsPure (false : Bool) AskOp.find := rfl
theorem find_not_prod : ¬ ProdTy (instrTrg (τ := Ty Unit) AskOp.find) := id

/-- The reply `input 1` and the input `input 0`. -/
noncomputable def env : BoundEnv (CVal Unit AskOp) afterAsk :=
  BoundEnv.snoc (BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit AskOp (.base ())))
    (Code.input 1 : CVal Unit AskOp (.base ()))

theorem env_separated : Separated env := by
  intro i j a b hi hj heq
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · next j =>
    cases j using Fin.cases with
    | zero => cases heq
    | succ j => exact j.elim0
  · next i =>
    cases i using Fin.cases with
    | zero => cases heq
    | succ i => exact i.elim0
  · next i j => exact congrArg Fin.succ (Subsingleton.elim i j)

/-- `find` returns payload `input 5` on the reply and `input 6` on the
input. -/
noncomputable def ch : Choice Unit AskOp :=
  pinChoice (pinChoice leftChoice AskOp.find (Code.input 1) (Sum.inl (Code.input 5 : Code AskOp)))
    AskOp.find (Code.input 0) (Sum.inl (Code.input 6 : Code AskOp))

theorem ch_total : ChoiceTotal false ch :=
  fun g hg _ => SumPayloadProofs.pinChoice_total
    (SumPayloadProofs.pinChoice_total (SumPayloadProofs.leftChoice_total pureSum) _ _ _) _ _ _ g hg

theorem find_reply : (choiceModel false ch).eval AskOp.find
    ((Free.ofSymbol (Φ := AskOp) (pe := false) findReply.arg).eval env) =
      pure (Sum.inl (Code.input 5 : Code AskOp)) := by
  refine SumPayloadProofs.eval_choice_sum find_pure find_not_prod _ ?_
  exact (SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.2)).trans
    (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem find_input : (choiceModel false ch).eval AskOp.find
    ((Free.ofSymbol (Φ := AskOp) (pe := false) findInput.arg).eval env) =
      pure (Sum.inl (Code.input 6 : Code AskOp)) := by
  refine SumPayloadProofs.eval_choice_sum find_pure find_not_prod _ ?_
  exact SumPayloadProofs.pinChoice_self _ _ _ _

private theorem pending_inj {x y : CVal Unit AskOp (instrSrc (τ := Ty Unit) AskOp.send)}
    (h : pending (α := Unit) AskOp.send x = pending AskOp.send y) : x = y := by
  have mine := (MixedProofs.mem_pending (f := AskOp.send) (x := x) (r := .error ⟨AskOp.send, x⟩)
    (w := 1)).mpr (.inl ⟨rfl, rfl⟩)
  rw [h] at mine
  rcases MixedProofs.mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · exact eq_of_heq (CCall.mk.inj (Except.error.inj hc)).2
  · cases hc

private theorem send_run {n : Nat} {Δ : BoundCtx (Ty Unit) n}
    (σ : BoundEnv (CVal Unit AskOp) Δ) (j : Fin n) (hj : Δ.get j = .base ()) :
    mrun (choiceModel false ch) (sendDerivation j hj) σ =
      pending (α := Unit) AskOp.send (cast (congrArg (CVal Unit AskOp) hj) (σ j)) := by
  change (mrun _ (varDerivation j hj) σ >>= (choiceModel false ch).eval AskOp.send) = _
  rw [SumPayloadProofs.mrun_var j hj σ]
  erw [pure_bind]
  exact SumPayloadProofs.eval_choice_effectful send_effectful _

private theorem sendFound_run (σ : BoundEnv (CVal Unit AskOp) (afterAsk.snoc ansTy)) {a : Code AskOp}
    (ha : σ 0 = Sum.inl a) :
    mrun (choiceModel false ch) sendFoundDerivation σ = pending (α := Unit) AskOp.send a :=
  (SumPayloadProofs.mrun_case_inl _ _
    ((SumPayloadProofs.mrun_var 0 rfl σ).trans (congrArg pure ha))).trans (send_run _ 0 rfl)

/-- Looking up the reply is separated from looking up the input: after the
reply `input 1`, the admissible choice `ch` finds different payloads. -/
theorem reply_ne_input :
    ¬ ValidAt false (askThenDerivation onReply sendFoundDerivation)
      (askThenDerivation onInput sendFoundDerivation) := by
  intro h
  have runs := ReplyQueryProofs.head_cancel ask_effectful askArg
    (ReplyQueryProofs.choiceRuns_of_validAt h)
  have run := runs ch ch_total env env_separated
  let v₅ : (i : Fin 1) → CVal Unit AskOp (instrTrg (τ := Ty Unit) (onReply i).op) :=
    fun _ => Sum.inl (Code.input 5 : Code AskOp)
  let v₆ : (i : Fin 1) → CVal Unit AskOp (instrTrg (τ := Ty Unit) (onInput i).op) :=
    fun _ => Sum.inl (Code.input 6 : Code AskOp)
  have first := (MultiQueryProofs.mrun_bind env onReply v₅ (fun _ => find_reply)
    sendFoundDerivation).trans (sendFound_run _ (a := Code.input 5) rfl)
  have second := (MultiQueryProofs.mrun_bind env onInput v₆ (fun _ => find_input)
    sendFoundDerivation).trans (sendFound_run _ (a := Code.input 6) rfl)
  have codes := pending_inj (first.symm.trans (run.trans second))
  cases codes

/-- Two shared requests: cancelling both heads in turn, then reflecting the
query lists over both replies. -/
theorem complete_two_asks {k k' : Nat} (q : Fin k → Query AskOp afterTwo)
    (q' : Fin k' → Query AskOp afterTwo)
    (hq : ∀ i, (q i).op = AskOp.find) (hq' : ∀ i, (q' i).op = AskOp.find)
    {body : Tm Empty AskOp (3 + k)} {body' : Tm Empty AskOp (3 + k')} {D : Ty Unit}
    (d : Derivation AskOp Γ₀ (answerCtx _ q) body D)
    (d' : Derivation AskOp Γ₀ (answerCtx _ q') body' D)
    (hb : ProdCalls (α := Unit) false body) (hb' : ProdCalls (α := Unit) false body')
    (h : ValidAt false
      (.let₁ (.op (f := AskOp.ask) askArg.derivation)
        (.let₁ (.op (f := AskOp.ask) askAgain.derivation) (bindDerivation q d)))
      (.let₁ (.op (f := AskOp.ask) askArg.derivation)
        (.let₁ (.op (f := AskOp.ask) askAgain.derivation) (bindDerivation q' d')))) :
    AbortEquiv false Γ₀ oneAtom
      (.let₁ (.op .ask (askArg.term (Φ := AskOp)))
        (.let₁ (.op .ask (askAgain.term (Φ := AskOp))) (bindQueries q body)))
      (.let₁ (.op .ask (askArg.term (Φ := AskOp)))
        (.let₁ (.op .ask (askAgain.term (Φ := AskOp))) (bindQueries q' body'))) D :=
  ReplyQueryProofs.request_congr askArg (ReplyQueryProofs.request_congr askAgain
    (ReplyQueryProofs.lists_reflect_runs pureSum q q'
      (fun i => by rw [hq i]; exact find_pure) (fun i => by rw [hq i]; exact find_not_prod)
      (fun i => by rw [hq' i]; exact find_pure) (fun i => by rw [hq' i]; exact find_not_prod)
      d d' hb hb'
      (ReplyQueryProofs.head_cancel ask_effectful askAgain
        (ReplyQueryProofs.head_cancel ask_effectful askArg
          (ReplyQueryProofs.choiceRuns_of_validAt h)))))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Example.ExampleProofs
