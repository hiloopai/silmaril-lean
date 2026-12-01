module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase

/-! # Proofs for a later test over an earlier slot -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice leftChoice)

theorem relay_effectful : ¬ IsPure (false : Bool) PhOp.relay := fun h => by cases h
theorem send_effectful : ¬ IsPure (false : Bool) PhOp.send := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := PhOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | peek => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | relay => cases hf
  | send => cases hf

theorem segF_pure : segF.TestsPure false := ⟨rfl, trivial, trivial⟩
theorem segPF_pure : segPF.TestsPure false :=
  ⟨rfl, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩

theorem segF_rank : ∀ q ∈ segF.keys, rk q.op ≤ 0 := by
  intro q hq
  simp only [segF, TestTree.keys, List.append_nil, List.mem_singleton] at hq
  subst hq
  exact Nat.le_refl _

theorem segPF_rank : ∀ q ∈ segPF.keys, rk q.op ≤ 0 := by
  intro q hq
  simp [segPF, TestTree.keys] at hq
  rcases hq with rfl | rfl <;> exact Nat.le_refl _

section OK

variable {n : Nat} {Θ : BoundCtx (Ty Unit) n}

theorem ret_ok (d k : Nat) : (PK d (k + 1)).ok (ret (Θ := Θ) d k) := ⟨.unit, trivial⟩

theorem sendStep_ok (j : Fin n) (hj : Θ.get j = .base ()) :
    (stepKit (false : Bool) (RankOK rk 2) (PK 2 0)).ok (sendStep j hj) :=
  ⟨send_effectful, trivial, (fun _ h => by cases h), ⟨.unit, trivial⟩⟩

theorem lookSeg_keys (j : Fin (n + 1)) (hj : (Θ.snoc (.base ())).get j = .base ()) :
    ∀ q ∈ (lookSeg j hj).keys, RankOK rk 1 q := by
  intro q hq
  simp only [lookSeg, TestTree.keys, List.append_nil, List.mem_singleton] at hq
  subst hq
  exact ⟨Nat.le_refl _, .inl rfl⟩

theorem relayStep_ok (ja : Fin n) (ha : Θ.get ja = .base ()) (jx : Fin (n + 1))
    (hx : (Θ.snoc (.base ())).get jx = .base ()) (sendB : Bool) :
    (stepKit (false : Bool) (RankOK rk 1) (PK 1 1)).ok (relayStep ja ha jx hx sendB) := by
  refine ⟨relay_effectful, ⟨rfl, trivial, trivial⟩, lookSeg_keys jx hx, ?_, ret_ok 1 0⟩
  cases sendB
  · exact sendStep_ok _ _
  · exact sendStep_ok _ _

end OK

theorem progA_ok : segF.LOK (PK 0 2) progA := ⟨relayStep_ok _ _ _ _ _, ret_ok 0 1⟩
theorem progC_ok : segF.LOK (PK 0 2) progC := ⟨relayStep_ok _ _ _ _ _, ret_ok 0 1⟩

theorem leafB_ok {X : Ty Unit} : (PK 0 2).ok (leafB (X := X)) := relayStep_ok _ _ _ _ _

theorem progB_ok : segPF.LOK (PK 0 2) progB :=
  ⟨⟨leafB_ok, ret_ok 0 1⟩, ⟨leafB_ok, ret_ok 0 1⟩⟩

theorem lookKey_mem : lookKey ∈ stepA.next.keys := List.mem_cons_self ..

/-- **The checked condition exceeds `UsesTop`.** `look(x)` passes the rank
condition at depth `1`, does not mention the reply `r`, and fails the
rank-zero condition, which is `UsesTop`. -/
theorem lookKey_exceeds :
    RankOK rk 1 lookKey ∧ ¬ lookKey.UsesTop ∧ ¬ RankOK (fun _ => (0 : Nat)) 1 lookKey :=
  ⟨⟨Nat.le_refl _, .inl rfl⟩, not_top, fun h => not_top ((PhaseProofs.rankOK_zero 0 lookKey).mp h)⟩
where
  not_top : ¬ lookKey.UsesTop := fun h => by
    change (2 : Fin 3) = 0 at h
    exact absurd h (by decide)

section Equal

theorem tpeek {n : Nat} (Γ : BoundCtx (Ty Unit) n) (j : Fin n) (hj : Γ.get j = .base ()) :
    HasType PhOp Γ₀ Γ (.op .peek (.bv j)) ansTy :=
  (opDerivation peek_trg (varDerivation (Φ := PhOp) (Δ := Γ) j hj)).toHasType

/-- **An added test before the request is natively omitted.** -/
theorem progB_equal :
    Equiv false Γ₀ oneAtom (segPF.term (.id _) (segPF.toFillL _ progB))
      (segF.term (.id _) (segF.toFillL _ progA)) .unit :=
  TestTreeProofs.case_insert (.op rfl .bv) (tpeek _ 0 rfl)
    (segF.derivation (.id _) (segF.toFillL _ progA)).toHasType

end Equal

section Runs

abbrev five : CVal Unit PhOp (.base ()) := (Code.input 5 : Code PhOp)
abbrev seven : CVal Unit PhOp (.base ()) := (Code.input 7 : Code PhOp)
abbrev nine : CVal Unit PhOp (.base ()) := (Code.input 9 : Code PhOp)

/-- `find(input 0) = inl (input 5)`, `look(input 0) = inl (input 9)`. -/
noncomputable def ch : Choice Unit PhOp :=
  pinChoice (pinChoice leftChoice PhOp.look (Code.input 0) (Sum.inl nine))
    PhOp.find (Code.input 0) (Sum.inl five)

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _

noncomputable def env : BoundEnv (CVal Unit PhOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit PhOp (.base ()))

abbrev c2 : BoundCtx (Ty Unit) 3 := c1.snoc (.base ())

noncomputable abbrev σ₂ : BoundEnv (CVal Unit PhOp) c2 := (env.snoc five).snoc seven

theorem find_root : (choiceModel false ch).eval PhOp.find
    ((Free.ofSymbol (Φ := PhOp) (pe := false) (findX.arg.rename (BoundCtx.Renaming.id oneAtom))).eval
      env) =
      pure (cast (congrArg (CVal Unit PhOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem look_x : (choiceModel false ch).eval PhOp.look
    ((Free.ofSymbol (Φ := PhOp) (pe := false) (lookKey.arg.rename (BoundCtx.Renaming.id c2))).eval
      σ₂) =
      pure (cast (congrArg (CVal Unit PhOp) look_trg.symm) (Sum.inl nine)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

private theorem pending_arg_inj {X : Type} {f : PhOp}
    {x y : CVal Unit PhOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit PhOp (instrTrg (τ := Ty Unit) f) → CObs Unit PhOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

private theorem step_run {m : Nat} {Γ : BoundCtx (Ty Unit) m} {K : LeafKit PhOp (Ty.unit : Ty Unit)}
    (KO : {n : Nat} → {Δ : BoundCtx (Ty Unit) (n + 1)} → Query PhOp Δ → Prop)
    (L : ReqStep K Γ) (hg : ¬ IsPure (false : Bool) L.g) (σ : BoundEnv (CVal Unit PhOp) Γ) :
    mrun (choiceModel false ch) ((stepKit (false : Bool) KO K).deriv L) σ =
      (pending L.g ((Free.ofSymbol (Φ := PhOp) (pe := false) L.a).eval σ) >>= fun y =>
        mrun (choiceModel false ch) (L.next.derivation (.id _) (L.next.toFillL K L.fill))
          (σ.snoc y)) :=
  ReplyQueryProofs.mrun_request hg L.a _ σ

/-- `find(x) = inl a` selects the request step. -/
private theorem seg1_run (F : segF.LFill (PK 0 2)) :
    mrun (choiceModel false ch) (segF.derivation (.id _) (segF.toFillL _ F)) env =
      mrun (choiceModel false ch) ((PK 0 2).deriv F.1) (env.snoc five) :=
  SumPayloadProofs.mrun_query_inl find_trg _ _ _ env find_root

/-- After the reply, `look(x) = inl b`. -/
private theorem seg2_run (F : (lookSeg (Θ := c1) 2 rfl).LFill (PK 1 1)) :
    mrun (choiceModel false ch) ((lookSeg (Θ := c1) 2 rfl).derivation (.id _)
      ((lookSeg (Θ := c1) 2 rfl).toFillL _ F)) σ₂ =
      mrun (choiceModel false ch) ((PK 1 1).deriv F.1) (σ₂.snoc nine) :=
  SumPayloadProofs.mrun_query_inl look_trg _ _ _ σ₂ look_x

abbrev c3 : BoundCtx (Ty Unit) 4 := c2.snoc (.base ())

/-- **The later test over an earlier slot is observable.** Sending the
payload `b` of `look(x)`, tested after the reply, is separated from sending
the earlier payload `a`. -/
theorem later_payload_separates :
    ¬ ValidAt false (segF.derivation (.id _) (segF.toFillL _ progA))
      (segF.derivation (.id _) (segF.toFillL _ progC)) := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have run₁ := (step_run (RankOK rk 1) stepA relay_effectful _).symm.trans
    ((seg1_run progA).symm.trans (run₀.trans ((seg1_run progC).trans
      (step_run (RankOK rk 1) stepC relay_effectful _))))
  have run₂ := ReplyQueryProofs.pending_cancel run₁ seven
  have run₃ := (step_run (RankOK rk 2) (sendStep (Θ := c3) 0 rfl) send_effectful _).symm.trans
    ((seg2_run stepA.fill).symm.trans (run₂.trans ((seg2_run stepC.fill).trans
      (step_run (RankOK rk 2) (sendStep (Θ := c3) ((0 : Fin 2).succ.succ) rfl) send_effectful _))))
  have codes : (Code.input 9 : Code PhOp) = Code.input 5 := pending_arg_inj run₃
  cases codes

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Phase.Example.ExampleProofs
