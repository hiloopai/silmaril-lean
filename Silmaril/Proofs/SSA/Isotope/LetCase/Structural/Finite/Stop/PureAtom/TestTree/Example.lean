module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree

/-! # Proofs for two lookups in opposite orders -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)
open SumPayloadProofs (pinChoice leftChoice)

theorem pureSum : PureSum (α := Unit) (Φ := TestOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | send => cases hf

theorem findFirst_pure : findFirst.TestsPure false := ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩
theorem lookFirst_pure : lookFirst.TestsPure false := ⟨rfl, ⟨rfl, trivial, trivial⟩, trivial⟩
theorem findOnly_pure : findOnly.TestsPure false := ⟨rfl, trivial, trivial⟩

theorem sendLeaf_ok {n : Nat} {Γ : BoundCtx (Ty Unit) n} (j : Fin n) (hj : Γ.get j = .base ()) :
    ProdCalls (α := Unit) (false : Bool) (sendLeaf j hj).body :=
  ⟨fun _ => trivial, trivial⟩

theorem findFirstAt_ok (j : Fin 3) (hj : twoCtx.get j = .base ()) :
    findFirst.BodiesOK false (findFirstAt j hj) :=
  ⟨⟨sendLeaf_ok j hj, trivial⟩, trivial⟩

theorem lookFirstAt_ok (j : Fin 3) (hj : twoCtx.get j = .base ()) :
    lookFirst.BodiesOK false (lookFirstAt j hj) :=
  ⟨⟨sendLeaf_ok j hj, trivial⟩, trivial⟩

/-- **Case insertion.** Testing `look(x)` and ignoring its answer is natively
not testing it. -/
theorem ignore_equiv :
    Equiv false Γ₀ oneAtom (findFirst.term (BoundCtx.Renaming.id _) findFirstIgnore)
      (findOnly.term (BoundCtx.Renaming.id _) findOnlySend) .unit := by
  have te : HasType TestOp Γ₀ oneAtom (.op .find (.bv 0)) ansTy :=
    (opDerivation find_trg (varDerivation (Φ := TestOp) (Δ := oneAtom) 0 rfl)).toHasType
  have tl : HasType TestOp Γ₀ (oneAtom.snoc (.base ())) (.op .look (.bv 1)) ansTy :=
    (opDerivation look_trg (varDerivation (Φ := TestOp) (Δ := oneAtom.snoc (.base ())) 1 rfl)).toHasType
  have ts : HasType TestOp Γ₀ (oneAtom.snoc (.base ())) (.op .send (.bv 0)) .unit :=
    (sendLeaf (Γ := oneAtom.snoc (.base ())) 0 rfl).deriv.toHasType
  change Equiv false Γ₀ oneAtom
    (.case (.op TestOp.find (.bv 0)) (.case (.op TestOp.look (.bv 1)) (.op TestOp.send (.bv 1))
      (.op TestOp.send (.bv 1))) .unit : Tm Empty TestOp 1)
    (.case (.op TestOp.find (.bv 0)) (.op TestOp.send (.bv 0)) .unit) _
  exact Equiv.case (.refl te) (TestTreeProofs.case_insert (.op rfl .bv) tl ts) (.refl .unit)

section Runs

/-- `find(input 0) = inl (input 5)`, `look(input 0) = inl (input 6)`. -/
noncomputable def ch : Choice Unit TestOp :=
  pinChoice (pinChoice leftChoice TestOp.look (Code.input 0) (Sum.inl (Code.input 6 : Code TestOp)))
    TestOp.find (Code.input 0) (Sum.inl (Code.input 5 : Code TestOp))

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _

abbrev five : CVal Unit TestOp (.base ()) := (Code.input 5 : Code TestOp)
abbrev six : CVal Unit TestOp (.base ()) := (Code.input 6 : Code TestOp)

noncomputable def env : BoundEnv (CVal Unit TestOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit TestOp (.base ()))

abbrev W₀ : BoundCtx.Renaming oneAtom oneAtom := BoundCtx.Renaming.id oneAtom
abbrev W₁ : BoundCtx.Renaming oneAtom (oneAtom.snoc (.base ())) :=
  W₀.comp (BoundCtx.Renaming.succ oneAtom (.base ()))

theorem find_root : (choiceModel false ch).eval TestOp.find
    ((Free.ofSymbol (Φ := TestOp) (pe := false) (findKey.arg.rename W₀)).eval env) =
      pure (cast (congrArg (CVal Unit TestOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem find_inner : (choiceModel false ch).eval TestOp.find
    ((Free.ofSymbol (Φ := TestOp) (pe := false) (findKey.arg.rename W₁)).eval (env.snoc six)) =
      pure (cast (congrArg (CVal Unit TestOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem look_root : (choiceModel false ch).eval TestOp.look
    ((Free.ofSymbol (Φ := TestOp) (pe := false) (lookKey.arg.rename W₀)).eval env) =
      pure (cast (congrArg (CVal Unit TestOp) look_trg.symm) (Sum.inl six)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

theorem look_inner : (choiceModel false ch).eval TestOp.look
    ((Free.ofSymbol (Φ := TestOp) (pe := false) (lookKey.arg.rename W₁)).eval (env.snoc five)) =
      pure (cast (congrArg (CVal Unit TestOp) look_trg.symm) (Sum.inl six)) :=
  SumPayloadProofs.eval_choice_sum rfl id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

private theorem pending_inj {x y : CVal Unit TestOp (instrSrc (τ := Ty Unit) TestOp.send)}
    (h : pending (α := Unit) TestOp.send x = pending TestOp.send y) : x = y := by
  have mine := (MixedProofs.mem_pending (f := TestOp.send) (x := x) (r := .error ⟨TestOp.send, x⟩)
    (w := 1)).mpr (.inl ⟨rfl, rfl⟩)
  rw [h] at mine
  rcases MixedProofs.mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · exact eq_of_heq (CCall.mk.inj (Except.error.inj hc)).2
  · cases hc

private theorem send_run {n : Nat} {Γ : BoundCtx (Ty Unit) n}
    (σ : BoundEnv (CVal Unit TestOp) Γ) (j : Fin n) (hj : Γ.get j = .base ()) :
    mrun (choiceModel false ch) (sendLeaf j hj).deriv σ =
      pending (α := Unit) TestOp.send (cast (congrArg (CVal Unit TestOp) hj) (σ j)) := by
  change (mrun _ (varDerivation j hj) σ >>= (choiceModel false ch).eval TestOp.send) = _
  rw [SumPayloadProofs.mrun_var j hj σ]
  erw [pure_bind]
  exact SumPayloadProofs.eval_choice_effectful (fun h => by cases h) _

/-- `findFirst` reaches its first leaf with `a = input 5`, `b = input 6`. -/
private theorem findFirst_run (j : Fin 3) (hj : twoCtx.get j = .base ()) :
    mrun (choiceModel false ch) (findFirst.derivation (BoundCtx.Renaming.id _) (findFirstAt j hj))
      env = mrun (choiceModel false ch) (sendLeaf j hj).deriv
        ((env.snoc five).snoc six) :=
  (SumPayloadProofs.mrun_query_inl find_trg _ _ _ env find_root).trans
    (SumPayloadProofs.mrun_query_inl look_trg _ _ _ _ look_inner)

/-- `lookFirst` reaches its first leaf with `b = input 6`, `a = input 5`. -/
private theorem lookFirst_run (j : Fin 3) (hj : twoCtx.get j = .base ()) :
    mrun (choiceModel false ch) (lookFirst.derivation (BoundCtx.Renaming.id _) (lookFirstAt j hj))
      env = mrun (choiceModel false ch) (sendLeaf j hj).deriv
        ((env.snoc six).snoc five) :=
  (SumPayloadProofs.mrun_query_inl look_trg _ _ _ env look_root).trans
    (SumPayloadProofs.mrun_query_inl find_trg _ _ _ _ find_inner)

/-- **Distinguishable payloads.** Sending the `find` payload from one order
is separated from sending the `look` payload from the other order. -/
theorem find_ne_look :
    ¬ ValidAt false (findFirst.derivation (BoundCtx.Renaming.id _) (findFirstAt 1 rfl))
      (lookFirst.derivation (BoundCtx.Renaming.id _) (lookFirstAt 1 rfl)) := by
  intro h
  have run := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have codes := pending_inj ((send_run _ 1 rfl).symm.trans ((findFirst_run 1 rfl).symm.trans
    (run.trans ((lookFirst_run 1 rfl).trans (send_run _ 1 rfl)))))
  cases codes

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree.Example.ExampleProofs
