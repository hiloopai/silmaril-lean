module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure

/-! # Proofs for three test segments around two requests, as control trees -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice leftChoice)

theorem relay_effectful : ¬ IsPure (false : Bool) ClOp.relay := fun h => by cases h
theorem send_effectful : ¬ IsPure (false : Bool) ClOp.send := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := ClOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | relay => cases hf
  | send => cases hf

theorem opsX : progX.OpsOK false :=
  ⟨rfl, ⟨relay_effectful, ⟨rfl, ⟨relay_effectful, ⟨rfl, ⟨send_effectful, trivial⟩,
    ⟨send_effectful, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩
theorem opsX' : progX'.OpsOK false :=
  ⟨rfl, ⟨relay_effectful, ⟨rfl, ⟨relay_effectful, ⟨rfl, ⟨send_effectful, trivial⟩,
    ⟨send_effectful, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩
theorem opsY : progY.OpsOK false :=
  ⟨rfl, ⟨relay_effectful, ⟨rfl, ⟨rfl, ⟨relay_effectful, ⟨send_effectful, trivial⟩⟩,
    ⟨relay_effectful, ⟨send_effectful, trivial⟩⟩⟩, trivial⟩⟩, trivial⟩

theorem retX : progX.RetOK false fillX :=
  ⟨⟨⟨⟨.unit, trivial⟩, ⟨.unit, trivial⟩⟩, ⟨.unit, trivial⟩⟩, ⟨.unit, trivial⟩⟩
theorem retX' : progX'.RetOK false fillX' :=
  ⟨⟨⟨⟨.unit, trivial⟩, ⟨.unit, trivial⟩⟩, ⟨.unit, trivial⟩⟩, ⟨.unit, trivial⟩⟩
theorem retY : progY.RetOK false fillY :=
  ⟨⟨⟨⟨.unit, trivial⟩, ⟨.unit, trivial⟩⟩, ⟨.unit, trivial⟩⟩, ⟨.unit, trivial⟩⟩

/-- **Completeness for the pair, by the rank-free theorem.** -/
theorem completeXY :
    AbortEquiv false Γ₀ oneAtom (progX.term fillX) (progY.term fillY) .unit ↔
      ValidAt false (progX.derivation fillX) (progY.derivation fillY) :=
  ClosureProofs.ctl_iff pureSum progX progY fillX fillY opsX opsY retX retY

section Equal

variable {n : Nat}

theorem tfind (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType ClOp Γ₀ Γ (.op .find (.bv j)) ansTy :=
  (opDerivation find_trg (varDerivation (Φ := ClOp) (Δ := Γ) j hj)).toHasType

theorem tlook (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType ClOp Γ₀ Γ (.op .look (.bv j)) ansTy :=
  (opDerivation look_trg (varDerivation (Φ := ClOp) (Δ := Γ) j hj)).toHasType

theorem trelay (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType ClOp Γ₀ Γ (.op .relay (.bv j)) (.base ()) :=
  (Derivation.op (f := ClOp.relay) (varDerivation (Φ := ClOp) (Δ := Γ) j hj) :
    Derivation ClOp Γ₀ Γ _ _).toHasType

/-- `send(j); ()`. -/
abbrev sendTm {m : Nat} (j : Fin m) : Tm Empty ClOp m := .let₁ (.op .send (.bv j)) .unit

theorem tsend (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType ClOp Γ₀ Γ (sendTm j) .unit :=
  .let₁ (Derivation.op (f := ClOp.send) (varDerivation (Φ := ClOp) (Δ := Γ) j hj) :
    Derivation ClOp Γ₀ Γ _ _).toHasType .unit

/-- `r₂ ← relay(b); case look(x) of inl c ⇒ send(c) | inr ⇒ send(b)` over `x, a, r₁, b`. -/
abbrev innerX : Tm Empty ClOp 4 :=
  .let₁ (.op .relay (.bv 0)) (.case (.op .look (.bv 4)) (sendTm 0) (sendTm 2))

/-- **A positive native equality.** `progX` is natively `progY`. -/
theorem progX_equal :
    Equiv false Γ₀ oneAtom (progX.term fillX) (progY.term fillY) .unit := by
  have tS : HasType ClOp Γ₀ c3 innerX .unit :=
    .let₁ (trelay c3 0 rfl) (.case (tlook c4 4 rfl) (tsend _ 0 rfl) (tsend _ 2 rfl))
  have ins : Equiv false Γ₀ c3 innerX
      (.case (.op .look (.bv 3)) (innerX.rename Fin.succ) (innerX.rename Fin.succ)) .unit :=
    (TestTreeProofs.case_insert (.op rfl .bv) (tlook c3 3 rfl) tS).symm
  have tSr : ∀ X : Ty Unit, HasType ClOp Γ₀ (c3.snoc X) (innerX.rename Fin.succ) .unit :=
    fun X => tS.rename (BoundCtx.Renaming.succ c3 X)
  have left := RecallProofs.recall_left (pe := (false : Bool)) (f := ClOp.look) (g := ClOp.relay)
    (Γ := c3) rfl look_trg (.var 3 () rfl : Symbol c3 (.base ()))
    (.var 1 () rfl : Symbol (c3.snoc (.base ())) (.base ()))
    (t := sendTm 0) (u := sendTm 3) (tsend _ 0 rfl) (tsend _ 3 rfl) (tSr .unit)
  have right := RecallProofs.recall_right (pe := (false : Bool)) (f := ClOp.look) (g := ClOp.relay)
    (Γ := c3) rfl look_trg (.var 3 () rfl : Symbol c3 (.base ()))
    (.var 1 () rfl : Symbol (c3.snoc .unit) (.base ()))
    (t := sendTm 0) (u := sendTm 3)
    (.let₁ (trelay _ 1 rfl) (tsend ((c3.snoc (.base ())).snoc (.base ())) 1 rfl)) (tsend _ 0 rfl)
    (tsend _ 3 rfl)
  exact Equiv.case (.refl (tfind _ 0 rfl))
    (Equiv.let₁ (.refl (trelay c1 0 rfl)) (Equiv.case (.refl (tfind c2 0 rfl))
      ((ins.trans left).trans right) (.refl .unit))) (.refl .unit)

end Equal

section Runs

abbrev five : CVal Unit ClOp (.base ()) := (Code.input 5 : Code ClOp)
abbrev seven : CVal Unit ClOp (.base ()) := (Code.input 7 : Code ClOp)
abbrev eight : CVal Unit ClOp (.base ()) := (Code.input 8 : Code ClOp)
abbrev nine : CVal Unit ClOp (.base ()) := (Code.input 9 : Code ClOp)
abbrev eleven : CVal Unit ClOp (.base ()) := (Code.input 11 : Code ClOp)

/-- `find(input 0) = inl (input 5)`, `find(input 7) = inl (input 8)`,
`look(input 0) = inl (input 9)`. -/
noncomputable def ch : Choice Unit ClOp :=
  pinChoice (pinChoice (pinChoice leftChoice ClOp.look (Code.input 0) (Sum.inl nine))
    ClOp.find (Code.input 7) (Sum.inl eight)) ClOp.find (Code.input 0) (Sum.inl five)

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _) _ _ _

noncomputable def env : BoundEnv (CVal Unit ClOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit ClOp (.base ()))

noncomputable abbrev σ₂ : BoundEnv (CVal Unit ClOp) c2 := (env.snoc five).snoc seven
noncomputable abbrev σ₄ : BoundEnv (CVal Unit ClOp) c4 := (σ₂.snoc eight).snoc eleven

theorem find_x : (choiceModel false ch).eval ClOp.find
    ((Free.ofSymbol (Φ := ClOp) (pe := false) (.var 0 () rfl : Symbol oneAtom (.base ()))).eval env) =
      pure (cast (congrArg (CVal Unit ClOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem find_r₁ : (choiceModel false ch).eval ClOp.find
    ((Free.ofSymbol (Φ := ClOp) (pe := false) (.var 0 () rfl : Symbol c2 (.base ()))).eval σ₂) =
      pure (cast (congrArg (CVal Unit ClOp) find_trg.symm) (Sum.inl eight)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.2)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

theorem look_x : (choiceModel false ch).eval ClOp.look
    ((Free.ofSymbol (Φ := ClOp) (pe := false) (.var 4 () rfl : Symbol c4 (.base ()))).eval σ₄) =
      pure (cast (congrArg (CVal Unit ClOp) look_trg.symm) (Sum.inl nine)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
        (SumPayloadProofs.pinChoice_self _ _ _ _)))

private theorem pending_arg_inj {X : Type} {f : ClOp}
    {x y : CVal Unit ClOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit ClOp (instrTrg (τ := Ty Unit) f) → CObs Unit ClOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

private theorem req_run {m : Nat} {Γ : BoundCtx (Ty Unit) m} (g : ClOp) (hg : ¬ IsPure (false : Bool) g)
    (a : Symbol Γ (instrSrc (τ := Ty Unit) g)) (t : ControlTree ClOp (Γ.snoc (instrTrg (τ := Ty Unit) g)))
    (F : t.Fill .unit) (σ : BoundEnv (CVal Unit ClOp) Γ) :
    mrun (choiceModel false ch) ((ControlTree.req g a t).derivation F) σ =
      (pending g ((Free.ofSymbol (Φ := ClOp) (pe := false) a).eval σ) >>= fun y =>
        mrun (choiceModel false ch) (t.derivation F) (σ.snoc y)) :=
  ReplyQueryProofs.mrun_request hg a _ σ

private theorem root_run (s : ControlTree ClOp c2) (F : (root s).Fill .unit) :
    mrun (choiceModel false ch) ((root s).derivation F) env =
      mrun (choiceModel false ch) ((ControlTree.req .relay (.var 0 () rfl) s).derivation F.1)
        (env.snoc five) :=
  SumPayloadProofs.mrun_query_inl find_trg _ _ _ env find_x

private theorem stage2_run (s : ControlTree ClOp c4) (F : (stage2 s).Fill .unit) :
    mrun (choiceModel false ch) ((stage2 s).derivation F) σ₂ =
      mrun (choiceModel false ch) ((ControlTree.req .relay (.var 0 () rfl) s).derivation F.1)
        (σ₂.snoc eight) :=
  SumPayloadProofs.mrun_query_inl find_trg _ _ _ σ₂ find_r₁

private theorem stageX3_run (F : stageX3.Fill .unit) :
    mrun (choiceModel false ch) (stageX3.derivation F) σ₄ =
      mrun (choiceModel false ch) ((sendT (Θ := c4.snoc (.base ())) 0 rfl).derivation F.1)
        (σ₄.snoc nine) :=
  SumPayloadProofs.mrun_query_inl look_trg _ _ _ σ₄ look_x

private theorem stageX3'_run (F : stageX3'.Fill .unit) :
    mrun (choiceModel false ch) (stageX3'.derivation F) σ₄ =
      mrun (choiceModel false ch) ((sendT (Θ := c4.snoc (.base ())) 2 rfl).derivation F.1)
        (σ₄.snoc nine) :=
  SumPayloadProofs.mrun_query_inl look_trg _ _ _ σ₄ look_x

/-- **The repeated payload is observed.** After two requests, sending the
payload `c` of `progX`'s later `look(x)` is separated from sending `b`. -/
theorem repeat_payload_separates :
    ¬ ValidAt false (progX.derivation fillX) (progX'.derivation fillX') := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have run₁ := (req_run .relay relay_effectful (.var 0 () rfl) (stage2 stageX3) fillX.1 _).symm.trans
    ((root_run _ fillX).symm.trans (run₀.trans ((root_run _ fillX').trans
      (req_run .relay relay_effectful (.var 0 () rfl) (stage2 stageX3') fillX'.1 _))))
  have run₂ := ReplyQueryProofs.pending_cancel run₁ seven
  have run₃ := (req_run .relay relay_effectful (.var 0 () rfl) stageX3 fillX.1.1 _).symm.trans
    ((stage2_run _ fillX.1).symm.trans (run₂.trans ((stage2_run _ fillX'.1).trans
      (req_run .relay relay_effectful (.var 0 () rfl) stageX3' fillX'.1.1 _))))
  have run₄ := ReplyQueryProofs.pending_cancel run₃ eleven
  have run₅ := (req_run .send send_effectful (.var 0 () rfl) .leaf fillX.1.1.1 _).symm.trans
    ((stageX3_run fillX.1.1).symm.trans (run₄.trans ((stageX3'_run fillX'.1.1).trans
      (req_run .send send_effectful (.var 2 () rfl) .leaf fillX'.1.1.1 _))))
  have codes : (Code.input 9 : Code ClOp) = Code.input 8 := pending_arg_inj run₅
  cases codes

theorem repeat_payload_separates_native :
    ¬ AbortEquiv false Γ₀ oneAtom (progX.term fillX) (progX'.term fillX') .unit :=
  fun hab => repeat_payload_separates
    ((ClosureProofs.ctl_iff pureSum progX progX' fillX fillX' opsX opsX' retX retX').mp hab)

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Example.ExampleProofs
