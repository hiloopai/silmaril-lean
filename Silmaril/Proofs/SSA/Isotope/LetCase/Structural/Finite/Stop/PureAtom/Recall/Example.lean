module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Recall.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Recall

/-! # Proofs for recalling a pure key after a request -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Recall.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice leftChoice)

theorem relay_effectful : ¬ IsPure (false : Bool) RcOp.relay := fun h => by cases h
theorem send_effectful : ¬ IsPure (false : Bool) RcOp.send := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := RcOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | peek => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | relay => cases hf
  | send => cases hf

theorem segF_pure : segF.TestsPure false := ⟨rfl, trivial, trivial⟩
theorem segFP_pure : segFP.TestsPure false := ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩

section OK

variable {n : Nat} {Θ : BoundCtx (Ty Unit) n}

theorem sendStep_ok (j : Fin n) (hj : Θ.get j = .base ()) : K₁.ok (sendStep j hj) :=
  ⟨send_effectful, trivial, (fun _ h => by cases h), ⟨.unit, trivial⟩⟩

theorem ret₁_ok : K₁.ok (ret₁ (Θ := Θ)) := ⟨.unit, trivial⟩

end OK

theorem progB_ok : segF.LOK K₂ progB :=
  ⟨⟨relay_effectful, trivial, (fun _ h => by cases h), sendStep_ok _ _⟩, ⟨.unit, trivial⟩⟩

theorem progD_ok : segFP.LOK K₂ progD :=
  ⟨⟨⟨relay_effectful, trivial, (fun _ h => by cases h), sendStep_ok _ _⟩,
      ⟨relay_effectful, trivial, (fun _ h => by cases h), sendStep_ok _ _⟩⟩, ⟨.unit, trivial⟩⟩

theorem progA_ok : segF.LOK freeKit progA :=
  ⟨⟨relay_effectful, ⟨rfl, trivial, trivial⟩, (fun _ _ => trivial), ⟨sendStep_ok _ _, ret₁_ok⟩⟩,
    ⟨.unit, trivial⟩⟩

theorem progC_ok : segF.LOK freeKit progC :=
  ⟨⟨relay_effectful, ⟨rfl, trivial, trivial⟩, (fun _ _ => trivial), ⟨sendStep_ok _ _, sendStep_ok _ _⟩⟩,
    ⟨.unit, trivial⟩⟩

section Equal

variable {n : Nat}

theorem tfind (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType RcOp Γ₀ Γ (.op .find (.bv j)) ansTy :=
  (opDerivation find_trg (varDerivation (Φ := RcOp) (Δ := Γ) j hj)).toHasType

theorem tpeek (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType RcOp Γ₀ Γ (.op .peek (.bv j)) ansTy :=
  (opDerivation peek_trg (varDerivation (Φ := RcOp) (Δ := Γ) j hj)).toHasType

theorem trelay (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType RcOp Γ₀ Γ (.op .relay (.bv j)) (.base ()) :=
  (Derivation.op (f := RcOp.relay) (varDerivation (Φ := RcOp) (Δ := Γ) j hj) :
    Derivation RcOp Γ₀ Γ _ _).toHasType

/-- `send(j); ()`. -/
abbrev sendT {m : Nat} (j : Fin m) : Tm Empty RcOp m := .let₁ (.op .send (.bv j)) .unit

theorem tsend (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType RcOp Γ₀ Γ (sendT j) .unit :=
  .let₁ (Derivation.op (f := RcOp.send) (varDerivation (Φ := RcOp) (Δ := Γ) j hj) :
    Derivation RcOp Γ₀ Γ _ _).toHasType .unit

/-- **A repeated key after a request reuses the earlier payload.** Testing
`find(x)` again after `relay(a)` and sending its payload is natively sending
`a`. This is `step_recall_left` on the request step. -/
theorem progA_equal :
    Equiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ progA))
      (segF.term (.id _) (segF.toFillL _ progB)) .unit :=
  RecallProofs.step_recall_left (K := K₁) (KO := fun _ => True) (RaggedProofs.lawful_ragged 1)
    (f := RcOp.find) (g := RcOp.relay) rfl find_trg (.var 0 () rfl : Symbol oneAtom (.base ()))
    (.var 0 () rfl) (TestTree.leaf : TestTree RcOp c2 (c2.snoc (.base ())))
    (TestTree.leaf : TestTree RcOp c2 (c2.snoc .unit)) (sendStep (Θ := c2.snoc (.base ())) 0 rfl)
    (ret₁ (Θ := c2.snoc .unit)) .unit

/-- `r ← relay(a); case peek(x) of inl p ⇒ send(p) | inr ⇒ send(a)` over `x, a`. -/
abbrev stepCT : Tm Empty RcOp 2 := .let₁ (.op .relay (.bv 0)) (.case (.op .peek (.bv 2)) (sendT 0) (sendT 2))

/-- **A key added by the common basis, recalled after a request.**
Inserting `peek(x)` before the request, then specializing the later
`peek(x)` on both of its branches, turns `progC` into `progD`. -/
theorem progC_equal :
    Equiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ progC))
      (segFP.term (.id _) (segFP.toFillL _ progD)) .unit := by
  have tS : HasType RcOp Γ₀ c1 stepCT .unit :=
    .let₁ (trelay c1 0 rfl) (.case (tpeek c2 2 rfl) (tsend _ 0 rfl) (tsend _ 2 rfl))
  have ins : Equiv false Γ₀ c1 stepCT
      (.case (.op .peek (.bv 1)) (stepCT.rename Fin.succ) (stepCT.rename Fin.succ)) .unit :=
    (TestTreeProofs.case_insert (.op rfl .bv) (tpeek c1 1 rfl) tS).symm
  have tSr : ∀ X : Ty Unit, HasType RcOp Γ₀ (c1.snoc X) (stepCT.rename Fin.succ) .unit :=
    fun X => tS.rename (BoundCtx.Renaming.succ c1 X)
  have left := RecallProofs.recall_left (pe := (false : Bool)) (f := RcOp.peek) (g := RcOp.relay)
    (Γ := c1) rfl peek_trg (.var 1 () rfl : Symbol c1 (.base ()))
    (.var 1 () rfl : Symbol (c1.snoc (.base ())) (.base ()))
    (t := sendT 0) (u := sendT 3) (tsend _ 0 rfl) (tsend _ 3 rfl) (tSr .unit)
  have right := RecallProofs.recall_right (pe := (false : Bool)) (f := RcOp.peek) (g := RcOp.relay)
    (Γ := c1) rfl peek_trg (.var 1 () rfl : Symbol c1 (.base ()))
    (.var 1 () rfl : Symbol (c1.snoc .unit) (.base ()))
    (t := sendT 0) (u := sendT 3)
    (.let₁ (trelay _ 1 rfl) (tsend (c2.snoc (.base ())) 1 rfl)) (tsend _ 0 rfl) (tsend _ 3 rfl)
  exact Equiv.case (.refl (tfind _ 0 rfl)) ((ins.trans left).trans right) (.refl .unit)

end Equal

section Complete

/-- **Completeness with a repeated key after a request.** `progA` is
compared with any `raggedKit` program, with any pure first segment. -/
theorem completeA {k : Nat} {T' : TestTree RcOp oneAtom oneAtom}
    (F' : T'.LFill (raggedKit (C := (Ty.unit : Ty Unit)) (false : Bool) k))
    (hP' : T'.TestsPure false) (hF' : T'.LOK _ F') :
    AbortEquiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ progA))
        (T'.term (.id _) (T'.toFillL _ F')) .unit ↔
      ValidAt false (segF.derivation (.id _) (segF.toFillL _ progA))
        (T'.derivation (.id _) (T'.toFillL _ F')) := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  have hB : ValidAt false (segF.derivation (.id _) (segF.toFillL _ progB))
      (T'.derivation (.id _) (T'.toFillL _ F')) := Bool.BoolProofs.validAt_trans
    (validAt_of_abortEquiv (segF.derivation (.id _) (segF.toFillL _ progB))
      (segF.derivation (.id _) (segF.toFillL _ progA)) (.equiv progA_equal.symm)) h
  have core := (RaggedProofs.ragged_iff pureSum 2 k segF T' progB F' segF_pure hP' progB_ok hF').mpr hB
  have N : AbortEquiv false Γ₀ oneAtom _ _ .unit := .equiv progA_equal
  exact N.trans core

/-- **Completeness with a key tested only after a request.** -/
theorem completeC {k : Nat} {T' : TestTree RcOp oneAtom oneAtom}
    (F' : T'.LFill (raggedKit (C := (Ty.unit : Ty Unit)) (false : Bool) k))
    (hP' : T'.TestsPure false) (hF' : T'.LOK _ F') :
    AbortEquiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ progC))
        (T'.term (.id _) (T'.toFillL _ F')) .unit ↔
      ValidAt false (segF.derivation (.id _) (segF.toFillL _ progC))
        (T'.derivation (.id _) (T'.toFillL _ F')) := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  have hD : ValidAt false (segFP.derivation (.id _) (segFP.toFillL _ progD))
      (T'.derivation (.id _) (T'.toFillL _ F')) := Bool.BoolProofs.validAt_trans
    (validAt_of_abortEquiv (segFP.derivation (.id _) (segFP.toFillL _ progD))
      (segF.derivation (.id _) (segF.toFillL _ progC)) (.equiv progC_equal.symm)) h
  have core := (RaggedProofs.ragged_iff pureSum 2 k segFP T' progD F' segFP_pure hP' progD_ok hF').mpr hD
  have N : AbortEquiv false Γ₀ oneAtom _ _ .unit := .equiv progC_equal
  exact N.trans core

end Complete

section Runs

abbrev five : CVal Unit RcOp (.base ()) := (Code.input 5 : Code RcOp)
abbrev seven : CVal Unit RcOp (.base ()) := (Code.input 7 : Code RcOp)
abbrev nine : CVal Unit RcOp (.base ()) := (Code.input 9 : Code RcOp)

/-- `find(input 0) = inl (input 5)`, `peek(input 0) = inl (input 9)`. -/
noncomputable def ch : Choice Unit RcOp :=
  pinChoice (pinChoice leftChoice RcOp.peek (Code.input 0) (Sum.inl nine))
    RcOp.find (Code.input 0) (Sum.inl five)

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _

noncomputable def env : BoundEnv (CVal Unit RcOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit RcOp (.base ()))

noncomputable abbrev σ₂ : BoundEnv (CVal Unit RcOp) c2 := (env.snoc five).snoc seven

theorem find_root : (choiceModel false ch).eval RcOp.find
    ((Free.ofSymbol (Φ := RcOp) (pe := false) (findX.arg.rename (BoundCtx.Renaming.id oneAtom))).eval
      env) =
      pure (cast (congrArg (CVal Unit RcOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem peek_later : (choiceModel false ch).eval RcOp.peek
    ((Free.ofSymbol (Φ := RcOp) (pe := false)
      ((⟨.peek, .var 2 () rfl⟩ : Query RcOp c2).arg.rename (BoundCtx.Renaming.id c2))).eval σ₂) =
      pure (cast (congrArg (CVal Unit RcOp) peek_trg.symm) (Sum.inl nine)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

private theorem pending_arg_inj {X : Type} {f : RcOp}
    {x y : CVal Unit RcOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit RcOp (instrTrg (τ := Ty Unit) f) → CObs Unit RcOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

private theorem step_run {m : Nat} {Γ : BoundCtx (Ty Unit) m} {K : LeafKit RcOp (Ty.unit : Ty Unit)}
    (KO : {n : Nat} → {Δ : BoundCtx (Ty Unit) (n + 1)} → Query RcOp Δ → Prop)
    (L : ReqStep K Γ) (hg : ¬ IsPure (false : Bool) L.g) (σ : BoundEnv (CVal Unit RcOp) Γ) :
    mrun (choiceModel false ch) ((stepKit (false : Bool) KO K).deriv L) σ =
      (pending L.g ((Free.ofSymbol (Φ := RcOp) (pe := false) L.a).eval σ) >>= fun y =>
        mrun (choiceModel false ch) (L.next.derivation (.id _) (L.next.toFillL K L.fill))
          (σ.snoc y)) :=
  ReplyQueryProofs.mrun_request hg L.a _ σ

private theorem seg1_run (F : segF.LFill freeKit) :
    mrun (choiceModel false ch) (segF.derivation (.id _) (segF.toFillL _ F)) env =
      mrun (choiceModel false ch) (freeKit.deriv F.1) (env.snoc five) :=
  SumPayloadProofs.mrun_query_inl find_trg _ _ _ env find_root

private theorem seg2_run (F : peekSeg.LFill K₁) :
    mrun (choiceModel false ch) (peekSeg.derivation (.id _) (peekSeg.toFillL _ F)) σ₂ =
      mrun (choiceModel false ch) (K₁.deriv F.1) (σ₂.snoc nine) :=
  SumPayloadProofs.mrun_query_inl peek_trg _ _ _ σ₂ peek_later

abbrev c3 : BoundCtx (Ty Unit) 4 := c2.snoc (.base ())

/-- **The recalled payload is observed.** Sending the payload `p` of the
later `peek(x)` is separated from sending `a`. -/
theorem recalled_payload_separates :
    ¬ ValidAt false (segF.derivation (.id _) (segF.toFillL _ progC))
      (segF.derivation (.id _) (segF.toFillL _ progC')) := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have run₁ := (step_run (fun _ => True) (stepC true) relay_effectful _).symm.trans
    ((seg1_run progC).symm.trans (run₀.trans ((seg1_run progC').trans
      (step_run (fun _ => True) (stepC false) relay_effectful _))))
  have run₂ := ReplyQueryProofs.pending_cancel run₁ seven
  have run₃ := (step_run (K := retKit (C := (Ty.unit : Ty Unit)) (false : Bool)) (fun _ => True)
      (⟨RcOp.send, .var 0 () rfl, (TestTree.leaf : TestTree RcOp (c3.snoc .unit) (c3.snoc .unit)),
        (unitBody : LeafBody RcOp (c3.snoc .unit) .unit)⟩ :
        ReqStep (retKit (C := (Ty.unit : Ty Unit)) (false : Bool)) c3)
      send_effectful _).symm.trans
    ((seg2_run (stepC true).fill).symm.trans (run₂.trans ((seg2_run (stepC false).fill).trans
      (step_run (K := retKit (C := (Ty.unit : Ty Unit)) (false : Bool)) (fun _ => True)
        (⟨RcOp.send, .var 2 () rfl, (TestTree.leaf : TestTree RcOp (c3.snoc .unit) (c3.snoc .unit)),
        (unitBody : LeafBody RcOp (c3.snoc .unit) .unit)⟩ :
        ReqStep (retKit (C := (Ty.unit : Ty Unit)) (false : Bool)) c3)
        send_effectful _))))
  have codes : (Code.input 9 : Code RcOp) = Code.input 5 := pending_arg_inj run₃
  cases codes

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Recall.Example.ExampleProofs
