module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis

/-! # Proofs for three lookups in different orders before a request -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice leftChoice)

theorem send_effectful : ¬ IsPure (false : Bool) TriOp.send := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := TriOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | peek => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | send => cases hf

theorem findFirst_pure : findFirst.TestsPure false := ⟨rfl, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩⟩
theorem lookFirst_pure : lookFirst.TestsPure false := ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩
theorem findPeek_pure : findPeek.TestsPure false := ⟨rfl, trivial, ⟨rfl, trivial, trivial⟩⟩

theorem sendLeaf_ok {n : Nat} {Γ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Γ.get j = .base ()) :
    (sendLeaf j hj).OK (false : Bool) := ⟨⟨send_effectful, trivial⟩, .unit, trivial⟩

theorem doneLeaf_ok {n : Nat} {Γ : BoundCtx (Ty Unit) n} :
    (doneLeaf (Γ := Γ)).OK (false : Bool) := ⟨trivial, .unit, trivial⟩

theorem findFirstA_ok : findFirst.SpineOK false findFirstA :=
  ⟨⟨sendLeaf_ok _ _, sendLeaf_ok _ _⟩, ⟨doneLeaf_ok, doneLeaf_ok⟩⟩

theorem findPeekA_ok : findPeek.SpineOK false findPeekA :=
  ⟨sendLeaf_ok _ _, ⟨doneLeaf_ok, doneLeaf_ok⟩⟩

theorem findFirstSend_ok : findFirst.SpineOK false findFirstSend :=
  ⟨⟨sendLeaf_ok _ _, doneLeaf_ok⟩, ⟨doneLeaf_ok, doneLeaf_ok⟩⟩

theorem lookFirstSend_ok : lookFirst.SpineOK false lookFirstSend :=
  ⟨⟨sendLeaf_ok _ _, doneLeaf_ok⟩, doneLeaf_ok⟩

/-- **An omitted test.** Testing `look(x)` and sending `a` on both branches
is natively not testing it. -/
theorem omit_equal :
    Equiv false Γ₀ oneAtom (findFirst.term (.id _) (findFirst.toFill findFirstA))
      (findPeek.term (.id _) (findPeek.toFill findPeekA)) .unit := by
  have te : HasType TriOp Γ₀ oneAtom (.op .find (.bv 0)) ansTy :=
    (opDerivation find_trg (varDerivation (Φ := TriOp) (Δ := oneAtom) 0 rfl)).toHasType
  have tl : HasType TriOp Γ₀ (oneAtom.snoc (.base ())) (.op .look (.bv 1)) ansTy :=
    (opDerivation look_trg (varDerivation (Φ := TriOp) (Δ := oneAtom.snoc (.base ())) 1 rfl)).toHasType
  have ts := (sendLeaf (Γ := oneAtom.snoc (.base ())) 0 rfl).derivation.toHasType
  have tp : HasType TriOp Γ₀ (oneAtom.snoc .unit) (.op .peek (.bv 1)) ansTy :=
    (opDerivation peek_trg (varDerivation (Φ := TriOp) (Δ := oneAtom.snoc .unit) 1 rfl)).toHasType
  have tR : HasType TriOp Γ₀ (oneAtom.snoc .unit) (.case (.op .peek (.bv 1)) .unit .unit) .unit :=
    .case tp .unit .unit
  exact Equiv.case (.refl te) (TestTreeProofs.case_insert (.op rfl .bv) tl ts) (.refl tR)

section Runs

/-- `find(input 0) = inl (input 5)`, `look(input 0) = inl (input 6)`. -/
noncomputable def ch : Choice Unit TriOp :=
  pinChoice (pinChoice leftChoice TriOp.look (Code.input 0) (Sum.inl (Code.input 6 : Code TriOp)))
    TriOp.find (Code.input 0) (Sum.inl (Code.input 5 : Code TriOp))

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _

abbrev five : CVal Unit TriOp (.base ()) := (Code.input 5 : Code TriOp)
abbrev six : CVal Unit TriOp (.base ()) := (Code.input 6 : Code TriOp)

noncomputable def env : BoundEnv (CVal Unit TriOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit TriOp (.base ()))

abbrev W₀ : BoundCtx.Renaming oneAtom oneAtom := BoundCtx.Renaming.id oneAtom
abbrev W₁ : BoundCtx.Renaming oneAtom (oneAtom.snoc (.base ())) :=
  W₀.comp (BoundCtx.Renaming.succ oneAtom (.base ()))

theorem find_root : (choiceModel false ch).eval TriOp.find
    ((Free.ofSymbol (Φ := TriOp) (pe := false) (findKey.arg.rename W₀)).eval env) =
      pure (cast (congrArg (CVal Unit TriOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem find_inner : (choiceModel false ch).eval TriOp.find
    ((Free.ofSymbol (Φ := TriOp) (pe := false) (findKey.arg.rename W₁)).eval (env.snoc six)) =
      pure (cast (congrArg (CVal Unit TriOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem look_root : (choiceModel false ch).eval TriOp.look
    ((Free.ofSymbol (Φ := TriOp) (pe := false) (lookKey.arg.rename W₀)).eval env) =
      pure (cast (congrArg (CVal Unit TriOp) look_trg.symm) (Sum.inl six)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

theorem look_inner : (choiceModel false ch).eval TriOp.look
    ((Free.ofSymbol (Φ := TriOp) (pe := false) (lookKey.arg.rename W₁)).eval (env.snoc five)) =
      pure (cast (congrArg (CVal Unit TriOp) look_trg.symm) (Sum.inl six)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

private theorem pending_arg_inj {X : Type} {f : TriOp}
    {x y : CVal Unit TriOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit TriOp (instrTrg (τ := Ty Unit) f) → CObs Unit TriOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

abbrev leafCtx : BoundCtx (Ty Unit) 3 := (oneAtom.snoc (.base ())).snoc (.base ())

private theorem send_run (σ : BoundEnv (CVal Unit TriOp) leafCtx) (j : Fin 3)
    (hj : leafCtx.get j = .base ()) :
    mrun (choiceModel false ch) (sendLeaf j hj).derivation σ =
      (pending TriOp.send ((Free.ofSymbol (Φ := TriOp) (pe := false)
        (.var j () hj : Symbol leafCtx (.base ()))).eval σ) >>= fun y =>
          mrun (choiceModel false ch) (Derivation.unit (Φ := TriOp) (Γ := Γ₀)
            (β := leafCtx.snoc .unit)) (σ.snoc y)) :=
  ReplyQueryProofs.mrun_request send_effectful (.var j () hj) _ σ

private theorem findFirst_run :
    mrun (choiceModel false ch) (findFirst.derivation (.id _) (findFirst.toFill findFirstSend)) env =
      mrun (choiceModel false ch) (sendLeaf (Γ := leafCtx) 1 rfl).derivation
        ((env.snoc five).snoc six) :=
  (SumPayloadProofs.mrun_query_inl find_trg _ _ _ env find_root).trans
    (SumPayloadProofs.mrun_query_inl look_trg _ _ _ _ look_inner)

private theorem lookFirst_run :
    mrun (choiceModel false ch) (lookFirst.derivation (.id _) (lookFirst.toFill lookFirstSend)) env =
      mrun (choiceModel false ch) (sendLeaf (Γ := leafCtx) 1 rfl).derivation
        ((env.snoc six).snoc five) :=
  (SumPayloadProofs.mrun_query_inl look_trg _ _ _ env look_root).trans
    (SumPayloadProofs.mrun_query_inl find_trg _ _ _ _ find_inner)

/-- **A selected payload separates.** Sending the `find` payload from
`findFirst` is separated from sending the `look` payload from `lookFirst`. -/
theorem find_ne_look :
    ¬ ValidAt false (findFirst.derivation (.id _) (findFirst.toFill findFirstSend))
      (lookFirst.derivation (.id _) (lookFirst.toFill lookFirstSend)) := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have run := (send_run _ 1 rfl).symm.trans (findFirst_run.symm.trans
    (run₀.trans (lookFirst_run.trans (send_run _ 1 rfl))))
  have codes : (Code.input 5 : Code TriOp) = Code.input 6 := pending_arg_inj run
  cases codes

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis.Example.ExampleProofs
