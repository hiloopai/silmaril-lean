module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec

/-! # Proofs for repeated keys after a request -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice leftChoice)

theorem relay_effectful : ¬ IsPure (false : Bool) SsOp.relay := fun h => by cases h
theorem send_effectful : ¬ IsPure (false : Bool) SsOp.send := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := SsOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | peek => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | relay => cases hf
  | send => cases hf

theorem segF_pure : segF.TestsPure false := ⟨rfl, trivial, trivial⟩
theorem segFL_pure : segFL.TestsPure false := ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩

section OK

variable {n : Nat} {Θ : BoundCtx (Ty Unit) n}

theorem sendLeaf_ok (j : Fin n) (hj : Θ.get j = .base ()) : KS.ok (sendLeaf j hj) :=
  ⟨⟨send_effectful, trivial⟩, .unit, trivial⟩

theorem doneLeaf_ok : KS.ok (doneLeaf (Θ := Θ)) := ⟨trivial, .unit, trivial⟩

end OK

theorem stepA_ok (b : Bool) : KO.ok (Sum.inr (stepA b) : LeafBody SsOp c1 .unit ⊕ _) := by
  refine ⟨relay_effectful, ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩, (fun _ _ => trivial),
    ⟨⟨?_, doneLeaf_ok⟩, sendLeaf_ok _ _⟩⟩
  cases b
  · exact sendLeaf_ok _ _
  · exact sendLeaf_ok _ _

theorem stepC_ok (b : Bool) : KO.ok (Sum.inr (stepC b) : LeafBody SsOp c1 .unit ⊕ _) := by
  refine ⟨relay_effectful, ⟨rfl, trivial, trivial⟩, (fun _ _ => trivial), ⟨?_, sendLeaf_ok _ _⟩⟩
  cases b
  · exact sendLeaf_ok _ _
  · exact sendLeaf_ok _ _

theorem progA_ok : segF.LOK KO progA := ⟨stepA_ok false, ⟨.unit, trivial⟩⟩
theorem progA'_ok : segF.LOK KO progA' := ⟨stepA_ok true, ⟨.unit, trivial⟩⟩
theorem progC_ok : segF.LOK KO progC := ⟨stepC_ok true, ⟨.unit, trivial⟩⟩
theorem progC'_ok : segF.LOK KO progC' := ⟨stepC_ok false, ⟨.unit, trivial⟩⟩
theorem progD_ok : segFL.LOK KO progD :=
  ⟨⟨⟨relay_effectful, trivial, (fun _ _ => trivial), sendLeaf_ok _ _⟩,
      ⟨relay_effectful, trivial, (fun _ _ => trivial), sendLeaf_ok _ _⟩⟩, ⟨.unit, trivial⟩⟩

/-- **Completeness for a repeat below a fresh later case.** -/
theorem completeA {T' : TestTree SsOp oneAtom oneAtom} (F' : T'.LFill KO) (hP' : T'.TestsPure false)
    (hF' : T'.LOK _ F') :
    AbortEquiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ progA))
        (T'.term (.id _) (T'.toFillL _ F')) .unit ↔
      ValidAt false (segF.derivation (.id _) (segF.toFillL _ progA))
        (T'.derivation (.id _) (T'.toFillL _ F')) :=
  SegSpecProofs.seg2_iff pureSum DeepSegProofs.lawful_spine (DeepSegProofs.reflects_spine pureSum)
    segF T' progA F' segF_pure hP' progA_ok hF'

/-- **Completeness with a repeat of a basis-added key.** -/
theorem completeC {T' : TestTree SsOp oneAtom oneAtom} (F' : T'.LFill KO) (hP' : T'.TestsPure false)
    (hF' : T'.LOK _ F') :
    AbortEquiv false Γ₀ oneAtom (segF.term (.id _) (segF.toFillL _ progC))
        (T'.term (.id _) (T'.toFillL _ F')) .unit ↔
      ValidAt false (segF.derivation (.id _) (segF.toFillL _ progC))
        (T'.derivation (.id _) (T'.toFillL _ F')) :=
  SegSpecProofs.seg2_iff pureSum DeepSegProofs.lawful_spine (DeepSegProofs.reflects_spine pureSum)
    segF T' progC F' segF_pure hP' progC_ok hF'

section Runs

abbrev five : CVal Unit SsOp (.base ()) := (Code.input 5 : Code SsOp)
abbrev seven : CVal Unit SsOp (.base ()) := (Code.input 7 : Code SsOp)
abbrev eight : CVal Unit SsOp (.base ()) := (Code.input 8 : Code SsOp)
abbrev nine : CVal Unit SsOp (.base ()) := (Code.input 9 : Code SsOp)

noncomputable def env : BoundEnv (CVal Unit SsOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit SsOp (.base ()))

noncomputable abbrev σ₂ : BoundEnv (CVal Unit SsOp) c2 := (env.snoc five).snoc seven

private theorem pending_arg_inj {X : Type} {f : SsOp}
    {x y : CVal Unit SsOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit SsOp (instrTrg (τ := Ty Unit) f) → CObs Unit SsOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

private theorem step_run (ch : Choice Unit SsOp) {m : Nat} {Γ : BoundCtx (Ty Unit) m}
    (L : ReqStep KS Γ) (hg : ¬ IsPure (false : Bool) L.g) (σ : BoundEnv (CVal Unit SsOp) Γ) :
    mrun (choiceModel false ch) ((stepKit (false : Bool) (fun _ => True) KS).deriv L) σ =
      (pending L.g ((Free.ofSymbol (Φ := SsOp) (pe := false) L.a).eval σ) >>= fun y =>
        mrun (choiceModel false ch) (L.next.derivation (.id _) (L.next.toFillL KS L.fill))
          (σ.snoc y)) :=
  ReplyQueryProofs.mrun_request hg L.a _ σ

private theorem send_run (ch : Choice Unit SsOp) {m : Nat} {Θ : BoundCtx (Ty Unit) m} (j : Fin m)
    (hj : Θ.get j = .base ()) (σ : BoundEnv (CVal Unit SsOp) Θ) :
    mrun (choiceModel false ch) (KS.deriv (sendLeaf j hj)) σ =
      (pending SsOp.send ((Free.ofSymbol (Φ := SsOp) (pe := false)
        (.var j () hj : Symbol Θ (.base ()))).eval σ) >>= fun y =>
          mrun (choiceModel false ch) (Derivation.unit (Φ := SsOp) (Γ := Γ₀)
            (β := Θ.snoc .unit)) (σ.snoc y)) :=
  ReplyQueryProofs.mrun_request send_effectful (.var j () hj) _ σ

section A

/-- `find(input 0) = inl (input 5)`, `peek(input 7) = inl (input 8)`. -/
noncomputable def chA : Choice Unit SsOp :=
  pinChoice (pinChoice leftChoice SsOp.peek (Code.input 7) (Sum.inl eight))
    SsOp.find (Code.input 0) (Sum.inl five)

theorem chA_total : ChoiceTotal false chA :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _

private theorem seg1_run (ch : Choice Unit SsOp)
    (hfind : (choiceModel false ch).eval SsOp.find
      ((Free.ofSymbol (Φ := SsOp) (pe := false) (findX.arg.rename (BoundCtx.Renaming.id oneAtom))).eval
        env) = pure (cast (congrArg (CVal Unit SsOp) find_trg.symm) (Sum.inl five)))
    (F : segF.LFill KO) :
    mrun (choiceModel false ch) (segF.derivation (.id _) (segF.toFillL _ F)) env =
      mrun (choiceModel false ch) (KO.deriv F.1) (env.snoc five) :=
  SumPayloadProofs.mrun_query_inl find_trg _ _ _ env hfind

theorem findA_root : (choiceModel false chA).eval SsOp.find
    ((Free.ofSymbol (Φ := SsOp) (pe := false) (findX.arg.rename (BoundCtx.Renaming.id oneAtom))).eval
      env) = pure (cast (congrArg (CVal Unit SsOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem peek_r : (choiceModel false chA).eval SsOp.peek
    ((Free.ofSymbol (Φ := SsOp) (pe := false)
      ((⟨.peek, .var 0 () rfl⟩ : Query SsOp c2).arg.rename (BoundCtx.Renaming.id c2))).eval σ₂) =
      pure (cast (congrArg (CVal Unit SsOp) peek_trg.symm) (Sum.inl eight)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

theorem find_again : (choiceModel false chA).eval SsOp.find
    ((Free.ofSymbol (Φ := SsOp) (pe := false)
      ((⟨.find, .var 2 () rfl⟩ : Query SsOp c2).arg.rename
        ((BoundCtx.Renaming.id c2).comp (BoundCtx.Renaming.succ c2 (.base ()))))).eval
      (σ₂.snoc eight)) =
      pure (cast (congrArg (CVal Unit SsOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

private theorem segA_run (F : segA.LFill KS) :
    mrun (choiceModel false chA) (segA.derivation (.id _) (segA.toFillL _ F)) σ₂ =
      mrun (choiceModel false chA) (KS.deriv F.1.1) ((σ₂.snoc eight).snoc five) :=
  (SumPayloadProofs.mrun_query_inl peek_trg _ _ _ σ₂ peek_r).trans
    (SumPayloadProofs.mrun_query_inl find_trg _ _ _ _ find_again)

/-- **The payload of a repeat below a fresh later case is observed.**
Sending the payload `a'` of the repeated `find(x)` is separated from sending
`x`. -/
theorem repeat_payload_separates :
    ¬ ValidAt false (segF.derivation (.id _) (segF.toFillL _ progA))
      (segF.derivation (.id _) (segF.toFillL _ progA')) := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false chA)
    (SumPayloadProofs.choice_pure chA_total) h env
  have run₁ := (step_run chA (stepA false) relay_effectful _).symm.trans
    ((seg1_run chA findA_root progA).symm.trans (run₀.trans ((seg1_run chA findA_root progA').trans
      (step_run chA (stepA true) relay_effectful _))))
  have run₂ := ReplyQueryProofs.pending_cancel run₁ seven
  have run₃ := (send_run chA (Θ := (c2.snoc (.base ())).snoc (.base ())) 0 rfl _).symm.trans
    ((segA_run (stepA false).fill).symm.trans (run₂.trans ((segA_run (stepA true).fill).trans
      (send_run chA (Θ := (c2.snoc (.base ())).snoc (.base ())) 4 rfl _))))
  have codes : (Code.input 5 : Code SsOp) = Code.input 0 := pending_arg_inj run₃
  cases codes

end A

section C

/-- `find(input 0) = inl (input 5)`, `look(input 0) = inl (input 9)`. -/
noncomputable def chC : Choice Unit SsOp :=
  pinChoice (pinChoice leftChoice SsOp.look (Code.input 0) (Sum.inl nine))
    SsOp.find (Code.input 0) (Sum.inl five)

theorem chC_total : ChoiceTotal false chC :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _

theorem findC_root : (choiceModel false chC).eval SsOp.find
    ((Free.ofSymbol (Φ := SsOp) (pe := false) (findX.arg.rename (BoundCtx.Renaming.id oneAtom))).eval
      env) = pure (cast (congrArg (CVal Unit SsOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem look_later : (choiceModel false chC).eval SsOp.look
    ((Free.ofSymbol (Φ := SsOp) (pe := false)
      ((⟨.look, .var 2 () rfl⟩ : Query SsOp c2).arg.rename (BoundCtx.Renaming.id c2))).eval σ₂) =
      pure (cast (congrArg (CVal Unit SsOp) look_trg.symm) (Sum.inl nine)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

private theorem segC_run (F : segC.LFill KS) :
    mrun (choiceModel false chC) (segC.derivation (.id _) (segC.toFillL _ F)) σ₂ =
      mrun (choiceModel false chC) (KS.deriv F.1) (σ₂.snoc nine) :=
  SumPayloadProofs.mrun_query_inl look_trg _ _ _ σ₂ look_later

/-- **The payload of a repeated basis-added key is observed.** -/
theorem added_payload_separates :
    ¬ ValidAt false (segF.derivation (.id _) (segF.toFillL _ progC))
      (segF.derivation (.id _) (segF.toFillL _ progC')) := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false chC)
    (SumPayloadProofs.choice_pure chC_total) h env
  have run₁ := (step_run chC (stepC true) relay_effectful _).symm.trans
    ((seg1_run chC findC_root progC).symm.trans (run₀.trans ((seg1_run chC findC_root progC').trans
      (step_run chC (stepC false) relay_effectful _))))
  have run₂ := ReplyQueryProofs.pending_cancel run₁ seven
  have run₃ := (send_run chC (Θ := c2.snoc (.base ())) 0 rfl _).symm.trans
    ((segC_run (stepC true).fill).symm.trans (run₂.trans ((segC_run (stepC false).fill).trans
      (send_run chC (Θ := c2.snoc (.base ())) 2 rfl _))))
  have codes : (Code.input 9 : Code SsOp) = Code.input 5 := pending_arg_inj run₃
  cases codes

end C

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec.Example.ExampleProofs
