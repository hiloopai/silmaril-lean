module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute

/-! # Proofs for two lookups in either order before a request -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice leftChoice)

theorem send_effectful : ¬ IsPure (false : Bool) TwoOp.send := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := TwoOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | send => cases hf

theorem keys_ne : findKey ≠ lookKey := fun h => by
  have := congrArg Query.op h
  cases this

theorem sendLeaf_ok {n : Nat} {Γ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Γ.get j = .base ()) :
    (sendLeaf j hj).OK (false : Bool) := ⟨⟨send_effectful, trivial⟩, .unit, trivial⟩

theorem doneLeaf_ok {n : Nat} {Γ : BoundCtx (Ty Unit) n} :
    (doneLeaf (Γ := Γ)).OK (false : Bool) := ⟨trivial, .unit, trivial⟩

theorem findLookA_ok : findLook.SpineOK false findLookA :=
  ⟨⟨sendLeaf_ok _ _, sendLeaf_ok _ _⟩, ⟨sendLeaf_ok _ _, doneLeaf_ok⟩⟩

theorem lookFindA_ok : lookFind.SpineOK false lookFindA :=
  ⟨⟨sendLeaf_ok _ _, sendLeaf_ok _ _⟩, ⟨sendLeaf_ok _ _, doneLeaf_ok⟩⟩

theorem lookFindB_ok : lookFind.SpineOK false lookFindB :=
  ⟨⟨sendLeaf_ok _ _, sendLeaf_ok _ _⟩, ⟨sendLeaf_ok _ _, doneLeaf_ok⟩⟩

/-- **Reordering before a payload-dependent request.** -/
theorem reorder_equal :
    Equiv false Γ₀ oneAtom (findLook.spineTerm findLookA) (lookFind.spineTerm lookFindA) .unit := by
  have E := TestCommuteProofs.twoTests_commute (pe := (false : Bool)) find_trg look_trg rfl lookFindA
  have same : findLook.spineTerm (swapFill findKey lookKey find_trg look_trg lookFindA) =
      findLook.spineTerm findLookA := rfl
  rw [same] at E
  exact E.symm

section Runs

/-- `find(input 0) = inl (input 5)`, `look(input 0) = inl (input 6)`. -/
noncomputable def ch : Choice Unit TwoOp :=
  pinChoice (pinChoice leftChoice TwoOp.look (Code.input 0) (Sum.inl (Code.input 6 : Code TwoOp)))
    TwoOp.find (Code.input 0) (Sum.inl (Code.input 5 : Code TwoOp))

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _

abbrev five : CVal Unit TwoOp (.base ()) := (Code.input 5 : Code TwoOp)
abbrev six : CVal Unit TwoOp (.base ()) := (Code.input 6 : Code TwoOp)

noncomputable def env : BoundEnv (CVal Unit TwoOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit TwoOp (.base ()))

abbrev W₁ : BoundCtx.Renaming oneAtom (oneAtom.snoc (.base ())) :=
  BoundCtx.Renaming.succ oneAtom (.base ())

theorem find_root : (choiceModel false ch).eval TwoOp.find
    ((Free.ofSymbol (Φ := TwoOp) (pe := false) findKey.arg).eval env) =
      pure (cast (congrArg (CVal Unit TwoOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem find_inner : (choiceModel false ch).eval TwoOp.find
    ((Free.ofSymbol (Φ := TwoOp) (pe := false) (findKey.arg.rename W₁)).eval (env.snoc six)) =
      pure (cast (congrArg (CVal Unit TwoOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem look_root : (choiceModel false ch).eval TwoOp.look
    ((Free.ofSymbol (Φ := TwoOp) (pe := false) lookKey.arg).eval env) =
      pure (cast (congrArg (CVal Unit TwoOp) look_trg.symm) (Sum.inl six)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

theorem look_inner : (choiceModel false ch).eval TwoOp.look
    ((Free.ofSymbol (Φ := TwoOp) (pe := false) (lookKey.arg.rename W₁)).eval (env.snoc five)) =
      pure (cast (congrArg (CVal Unit TwoOp) look_trg.symm) (Sum.inl six)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

private theorem pending_arg_inj {X : Type} {f : TwoOp}
    {x y : CVal Unit TwoOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit TwoOp (instrTrg (τ := Ty Unit) f) → CObs Unit TwoOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

abbrev leafCtx : BoundCtx (Ty Unit) 3 := (oneAtom.snoc (.base ())).snoc (.base ())

private theorem send_run (σ : BoundEnv (CVal Unit TwoOp) leafCtx) (j : Fin 3)
    (hj : leafCtx.get j = .base ()) :
    mrun (choiceModel false ch) (sendLeaf j hj).derivation σ =
      (pending TwoOp.send ((Free.ofSymbol (Φ := TwoOp) (pe := false)
        (.var j () hj : Symbol leafCtx (.base ()))).eval σ) >>= fun y =>
          mrun (choiceModel false ch) (Derivation.unit (Φ := TwoOp) (Γ := Γ₀)
            (β := leafCtx.snoc .unit)) (σ.snoc y)) :=
  ReplyQueryProofs.mrun_request send_effectful (.var j () hj) _ σ

private theorem findLook_run :
    mrun (choiceModel false ch) (findLook.spineDerivation findLookA) env =
      mrun (choiceModel false ch) (sendLeaf (Γ := leafCtx) 1 rfl).derivation
        ((env.snoc five).snoc six) :=
  (SumPayloadProofs.mrun_query_inl find_trg _ _ _ env find_root).trans
    (SumPayloadProofs.mrun_query_inl look_trg _ _ _ _ look_inner)

private theorem lookFind_run :
    mrun (choiceModel false ch) (lookFind.spineDerivation lookFindB) env =
      mrun (choiceModel false ch) (sendLeaf (Γ := leafCtx) 1 rfl).derivation
        ((env.snoc six).snoc five) :=
  (SumPayloadProofs.mrun_query_inl look_trg _ _ _ env look_root).trans
    (SumPayloadProofs.mrun_query_inl find_trg _ _ _ _ find_inner)

/-- **A changed reachable argument separates.** Sending `a` from one order is
separated from sending `b` from the other. -/
theorem find_ne_look :
    ¬ ValidAt false (findLook.spineDerivation findLookA) (lookFind.spineDerivation lookFindB) := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have run := (send_run _ 1 rfl).symm.trans (findLook_run.symm.trans
    (run₀.trans (lookFind_run.trans (send_run _ 1 rfl))))
  have codes : (Code.input 5 : Code TwoOp) = Code.input 6 := pending_arg_inj run
  cases codes

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute.Example.ExampleProofs
