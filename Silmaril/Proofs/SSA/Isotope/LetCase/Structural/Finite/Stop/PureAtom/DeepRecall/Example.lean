module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepRecall.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepRecall

/-! # Proofs for a deeper repeat of a key pinned after the first request -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepRecall.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice leftChoice)

theorem relay_effectful : ¬ IsPure (false : Bool) DrOp.relay := fun h => by cases h
theorem send_effectful : ¬ IsPure (false : Bool) DrOp.send := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := DrOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | relay => cases hf
  | send => cases hf

theorem segF_pure : segF.TestsPure false := ⟨rfl, trivial, trivial⟩

theorem segF_rank : ∀ q ∈ segF.keys, rk q.op ≤ 0 := by
  intro q hq
  simp only [segF, TestTree.keys, List.append_nil, List.mem_singleton] at hq
  subst hq
  exact Nat.le_refl _

section OK

variable {n : Nat} {Θ : BoundCtx (Ty Unit) n}

theorem sendStep_ok (j : Fin n) (hj : Θ.get j = .base ()) : (PK 2 1).ok (sendStep j hj) :=
  ⟨send_effectful, trivial, (fun _ h => by cases h), ⟨.unit, trivial⟩⟩

theorem relaySend_ok (j : Fin n) (hj : Θ.get j = .base ()) (k : Fin (n + 1))
    (hk : (Θ.snoc (.base ())).get k = .base ()) :
    (PK 1 2).ok (Sum.inr (⟨.relay, .var j () hj, .leaf, sendStep k hk⟩ : ReqStep (PK 2 1) Θ) :
      LeafBody DrOp Θ .unit ⊕ _) :=
  ⟨relay_effectful, trivial, (fun _ h => by cases h), sendStep_ok _ _⟩

end OK

theorem seg2Q_keys : ∀ q ∈ seg2Q.keys, RankOK rk 1 q := by
  intro q hq
  simp [seg2Q, TestTree.keys] at hq
  rcases hq with rfl | rfl
  · exact ⟨Nat.zero_le _, .inr rfl⟩
  · exact ⟨Nat.le_refl _, .inl rfl⟩

theorem progQ_ok : segF.LOK (PK 0 3) progQ :=
  ⟨⟨relay_effectful, ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩, seg2Q_keys,
      ⟨⟨relaySend_ok _ _ _ _, relaySend_ok _ _ _ _⟩, ⟨.unit, trivial⟩⟩⟩, ⟨.unit, trivial⟩⟩

section Equal

variable {n : Nat}

theorem tfind (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType DrOp Γ₀ Γ (.op .find (.bv j)) ansTy :=
  (opDerivation find_trg (varDerivation (Φ := DrOp) (Δ := Γ) j hj)).toHasType

theorem tlook (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType DrOp Γ₀ Γ (.op .look (.bv j)) ansTy :=
  (opDerivation look_trg (varDerivation (Φ := DrOp) (Δ := Γ) j hj)).toHasType

theorem trelay (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType DrOp Γ₀ Γ (.op .relay (.bv j)) (.base ()) :=
  (Derivation.op (f := DrOp.relay) (varDerivation (Φ := DrOp) (Δ := Γ) j hj) :
    Derivation DrOp Γ₀ Γ _ _).toHasType

/-- `send(j); ()`. -/
abbrev sendT {m : Nat} (j : Fin m) : Tm Empty DrOp m := .let₁ (.op .send (.bv j)) .unit

theorem tsend (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType DrOp Γ₀ Γ (sendT j) .unit :=
  .let₁ (Derivation.op (f := DrOp.send) (varDerivation (Φ := DrOp) (Δ := Γ) j hj) :
    Derivation DrOp Γ₀ Γ _ _).toHasType .unit

/-- `r₂ ← relay(b); case look(x) of inl c ⇒ send(c) | inr ⇒ send(b)` over `x, a, r₁, b`. -/
abbrev innerP : Tm Empty DrOp 4 :=
  .let₁ (.op .relay (.bv 0)) (.case (.op .look (.bv 4)) (sendT 0) (sendT 2))

/-- **The deeper repeat is natively the earlier test.** Inserting `look(x)`
after `find(r₁) = inl b`, as the second-segment common basis does, and
recalling it after `r₂ ← relay(b)` on both branches, turns `progP` into
`progQ`. -/
theorem progP_equal :
    Equiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ (progP true)))
      (segF.term (.id _) (segF.toFillL _ progQ)) .unit := by
  have tS : HasType DrOp Γ₀ c3 innerP .unit :=
    .let₁ (trelay c3 0 rfl) (.case (tlook c4 4 rfl) (tsend _ 0 rfl) (tsend _ 2 rfl))
  have ins : Equiv false Γ₀ c3 innerP
      (.case (.op .look (.bv 3)) (innerP.rename Fin.succ) (innerP.rename Fin.succ)) .unit :=
    (TestTreeProofs.case_insert (.op rfl .bv) (tlook c3 3 rfl) tS).symm
  have tSr : ∀ X : Ty Unit, HasType DrOp Γ₀ (c3.snoc X) (innerP.rename Fin.succ) .unit :=
    fun X => tS.rename (BoundCtx.Renaming.succ c3 X)
  have left := RecallProofs.recall_left (pe := (false : Bool)) (f := DrOp.look) (g := DrOp.relay)
    (Γ := c3) rfl look_trg (.var 3 () rfl : Symbol c3 (.base ()))
    (.var 1 () rfl : Symbol (c3.snoc (.base ())) (.base ()))
    (t := sendT 0) (u := sendT 3) (tsend _ 0 rfl) (tsend _ 3 rfl) (tSr .unit)
  have right := RecallProofs.recall_right (pe := (false : Bool)) (f := DrOp.look) (g := DrOp.relay)
    (Γ := c3) rfl look_trg (.var 3 () rfl : Symbol c3 (.base ()))
    (.var 1 () rfl : Symbol (c3.snoc .unit) (.base ()))
    (t := sendT 0) (u := sendT 3)
    (.let₁ (trelay _ 1 rfl) (tsend ((c3.snoc (.base ())).snoc (.base ())) 1 rfl)) (tsend _ 0 rfl)
    (tsend _ 3 rfl)
  exact Equiv.case (.refl (tfind _ 0 rfl))
    (Equiv.let₁ (.refl (trelay c1 0 rfl)) (Equiv.case (.refl (tfind c2 0 rfl))
      ((ins.trans left).trans right) (.refl .unit))) (.refl .unit)

end Equal

/-- **Completeness for a deeper repeat created by a later basis.** `progP`
is compared with any ranked-phase program of bound `3`. -/
theorem completeP {k : Nat} {T' : TestTree DrOp oneAtom oneAtom} (F' : T'.LFill (PK 0 k))
    (hP' : T'.TestsPure false) (hr' : ∀ q ∈ T'.keys, rk q.op ≤ 0) (hF' : T'.LOK _ F') :
    AbortEquiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ (progP true)))
        (T'.term (.id _) (T'.toFillL _ F')) .unit ↔
      ValidAt false (segF.derivation (.id _) (segF.toFillL _ (progP true)))
        (T'.derivation (.id _) (T'.toFillL _ F')) := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  have hQ : ValidAt false (segF.derivation (.id _) (segF.toFillL _ progQ))
      (T'.derivation (.id _) (T'.toFillL _ F')) :=
    Bool.BoolProofs.validAt_trans
      (validAt_of_abortEquiv (segF.derivation (.id _) (segF.toFillL _ progQ))
        (segF.derivation (.id _) (segF.toFillL _ (progP true))) (.equiv progP_equal.symm)) h
  have core := (PhaseProofs.phase_iff rk pureSum 0 3 k segF T' progQ F' segF_pure hP' segF_rank hr'
    progQ_ok hF').mpr hQ
  have N : AbortEquiv false Γ₀ oneAtom _ _ .unit := .equiv progP_equal
  exact N.trans core

section Runs

abbrev five : CVal Unit DrOp (.base ()) := (Code.input 5 : Code DrOp)
abbrev seven : CVal Unit DrOp (.base ()) := (Code.input 7 : Code DrOp)
abbrev eight : CVal Unit DrOp (.base ()) := (Code.input 8 : Code DrOp)
abbrev nine : CVal Unit DrOp (.base ()) := (Code.input 9 : Code DrOp)
abbrev eleven : CVal Unit DrOp (.base ()) := (Code.input 11 : Code DrOp)

/-- `find(input 0) = inl (input 5)`, `find(input 7) = inl (input 8)`,
`look(input 0) = inl (input 9)`. -/
noncomputable def ch : Choice Unit DrOp :=
  pinChoice (pinChoice (pinChoice leftChoice DrOp.look (Code.input 0) (Sum.inl nine))
    DrOp.find (Code.input 7) (Sum.inl eight)) DrOp.find (Code.input 0) (Sum.inl five)

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _) _ _ _

noncomputable def env : BoundEnv (CVal Unit DrOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit DrOp (.base ()))

noncomputable abbrev σ₂ : BoundEnv (CVal Unit DrOp) c2 := (env.snoc five).snoc seven
noncomputable abbrev σ₄ : BoundEnv (CVal Unit DrOp) c4 := (σ₂.snoc eight).snoc eleven

theorem find_x : (choiceModel false ch).eval DrOp.find
    ((Free.ofSymbol (Φ := DrOp) (pe := false) (findX.arg.rename (BoundCtx.Renaming.id oneAtom))).eval
      env) = pure (cast (congrArg (CVal Unit DrOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem find_r₁ : (choiceModel false ch).eval DrOp.find
    ((Free.ofSymbol (Φ := DrOp) (pe := false)
      ((⟨.find, .var 0 () rfl⟩ : Query DrOp c2).arg.rename (BoundCtx.Renaming.id c2))).eval σ₂) =
      pure (cast (congrArg (CVal Unit DrOp) find_trg.symm) (Sum.inl eight)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.2)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

theorem look_x : (choiceModel false ch).eval DrOp.look
    ((Free.ofSymbol (Φ := DrOp) (pe := false)
      ((⟨.look, .var 4 () rfl⟩ : Query DrOp c4).arg.rename (BoundCtx.Renaming.id c4))).eval σ₄) =
      pure (cast (congrArg (CVal Unit DrOp) look_trg.symm) (Sum.inl nine)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
        (SumPayloadProofs.pinChoice_self _ _ _ _)))

private theorem pending_arg_inj {X : Type} {f : DrOp}
    {x y : CVal Unit DrOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit DrOp (instrTrg (τ := Ty Unit) f) → CObs Unit DrOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

private theorem step_run {m : Nat} {Γ : BoundCtx (Ty Unit) m} {K : LeafKit DrOp (Ty.unit : Ty Unit)}
    (KO : {n : Nat} → {Δ : BoundCtx (Ty Unit) (n + 1)} → Query DrOp Δ → Prop)
    (L : ReqStep K Γ) (hg : ¬ IsPure (false : Bool) L.g) (σ : BoundEnv (CVal Unit DrOp) Γ) :
    mrun (choiceModel false ch) ((stepKit (false : Bool) KO K).deriv L) σ =
      (pending L.g ((Free.ofSymbol (Φ := DrOp) (pe := false) L.a).eval σ) >>= fun y =>
        mrun (choiceModel false ch) (L.next.derivation (.id _) (L.next.toFillL K L.fill))
          (σ.snoc y)) :=
  ReplyQueryProofs.mrun_request hg L.a _ σ

private theorem seg1_run (F : segF.LFill KP0) :
    mrun (choiceModel false ch) (segF.derivation (.id _) (segF.toFillL _ F)) env =
      mrun (choiceModel false ch) (KP0.deriv F.1) (env.snoc five) :=
  SumPayloadProofs.mrun_query_inl find_trg _ _ _ env find_x

private theorem seg2_run (F : seg2P.LFill KP1) :
    mrun (choiceModel false ch) (seg2P.derivation (.id _) (seg2P.toFillL _ F)) σ₂ =
      mrun (choiceModel false ch) (KP1.deriv F.1) (σ₂.snoc eight) :=
  SumPayloadProofs.mrun_query_inl find_trg _ _ _ σ₂ find_r₁

private theorem seg3_run (F : seg3P.LFill (PK 2 1)) :
    mrun (choiceModel false ch) (seg3P.derivation (.id _) (seg3P.toFillL _ F)) σ₄ =
      mrun (choiceModel false ch) ((PK 2 1).deriv F.1) (σ₄.snoc nine) :=
  SumPayloadProofs.mrun_query_inl look_trg _ _ _ σ₄ look_x

/-- **The deeper repeat is observed.** After two requests, sending the
payload `c` of the later `look(x)` is separated from sending `b`. -/
theorem deeper_payload_separates :
    ¬ ValidAt false (segF.derivation (.id _) (segF.toFillL _ (progP true)))
      (segF.derivation (.id _) (segF.toFillL _ (progP false))) := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have run₁ := (step_run (fun _ => True) (step1P true) relay_effectful _).symm.trans
    ((seg1_run (progP true)).symm.trans (run₀.trans ((seg1_run (progP false)).trans
      (step_run (fun _ => True) (step1P false) relay_effectful _))))
  have run₂ := ReplyQueryProofs.pending_cancel run₁ seven
  have run₃ := (step_run (fun _ => True) (step2P true) relay_effectful _).symm.trans
    ((seg2_run (step1P true).fill).symm.trans (run₂.trans ((seg2_run (step1P false).fill).trans
      (step_run (fun _ => True) (step2P false) relay_effectful _))))
  have run₄ := ReplyQueryProofs.pending_cancel run₃ eleven
  have run₅ := (step_run (K := PK 3 0) (RankOK rk 3)
      (⟨DrOp.send, .var 0 () rfl, (TestTree.leaf : TestTree DrOp ((c4.snoc (.base ())).snoc .unit)
        ((c4.snoc (.base ())).snoc .unit)), (unitBody : LeafBody DrOp _ .unit)⟩ :
        ReqStep (PK 3 0) (c4.snoc (.base ()))) send_effectful _).symm.trans
    ((seg3_run (step2P true).fill).symm.trans (run₄.trans ((seg3_run (step2P false).fill).trans
      (step_run (K := PK 3 0) (RankOK rk 3)
        (⟨DrOp.send, .var 2 () rfl, (TestTree.leaf : TestTree DrOp ((c4.snoc (.base ())).snoc .unit)
          ((c4.snoc (.base ())).snoc .unit)), (unitBody : LeafBody DrOp _ .unit)⟩ :
          ReqStep (PK 3 0) (c4.snoc (.base ()))) send_effectful _))))
  have codes : (Code.input 9 : Code DrOp) = Code.input 8 := pending_arg_inj run₅
  cases codes

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepRecall.Example.ExampleProofs
