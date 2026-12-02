module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.PureLet2.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src

/-! # Proofs for destructuring a product-valued pure call -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PureLet2Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem pp_pure : IsPure (false : Bool) LOp.pp := rfl
theorem test_pure : IsPure (false : Bool) LOp.test := rfl
theorem keep_eff : ¬ IsPure (false : Bool) LOp.keep := fun h => by cases h
theorem pp_prod : ProdTy (instrTrg (τ := Ty Unit) LOp.pp) := And.intro True.intro True.intro

theorem pureSum : PureSum (α := Unit) (Φ := LOp) false := by
  intro f hf
  cases f with
  | pp => exact ⟨trivial, trivial⟩
  | test => exact ⟨trivial, trivial⟩
  | keep => exact absurd hf keep_eff

abbrev xF : Free LOp (false : Bool) oneAtom (.base ()) := .var 0 () rfl

/-- `let (a, b) = pp(v) in a` and `… in b`. -/
abbrev fstF {n : Nat} {Δ : BoundCtx (Ty Unit) n} (v : Free LOp (false : Bool) Δ (.base ())) :
    Free LOp (false : Bool) Δ (.base ()) := .app LOp.pp rfl pp_prod () (.fst (.here ())) v
abbrev sndF {n : Nat} {Δ : BoundCtx (Ty Unit) n} (v : Free LOp (false : Bool) Δ (.base ())) :
    Free LOp (false : Bool) Δ (.base ()) := .app LOp.pp rfl pp_prod () (.snd (.here ())) v

/-- The variable `x` under the test's binder. -/
abbrev xU : Free LOp (false : Bool) (oneAtom.snoc .unit) (.base ()) := .var 1 () rfl

section Source

theorem keep_src {n : Nat} {Δ : BoundCtx (Ty Unit) n} (v : Free LOp (false : Bool) Δ (.base ())) :
    DispSrc (false : Bool) Δ .unit (keepT v.term) :=
  .req LOp.keep v keep_eff .unit (fun sh => match sh with
    | .unit => .ret .unit .unit trivial)

theorem explicitB_src : DispSrc (false : Bool) oneAtom .unit explicitB :=
  .case LOp.test (fstF xF) test_trg test_pure (.let₁ (.op (PureAtomProofs.free_typed (sndF xU))) .unit) .unit
    (fun sh => match sh with
      | .unit => keep_src (sndF xF))
    (fun sh => match sh with
      | .unit => .ret .unit .unit trivial)

theorem explicitA_src : DispSrc (false : Bool) oneAtom .unit explicitA :=
  .case LOp.test (fstF xF) test_trg test_pure (.let₁ (.op (PureAtomProofs.free_typed (fstF xU))) .unit) .unit
    (fun sh => match sh with
      | .unit => keep_src (fstF xF))
    (fun sh => match sh with
      | .unit => .ret .unit .unit trivial)

theorem destr_body_typed : HasType LOp Γ₀ ((oneAtom.snoc (.base ())).snoc (.base ()))
    (.case (.op .test (.bv 1)) (keepT (.bv 1)) .unit) .unit :=
  .case (.op .bv) (.let₁ (.op .bv) .unit) .unit

theorem swapped_body_typed : HasType LOp Γ₀ ((oneAtom.snoc (.base ())).snoc (.base ()))
    (.case (.op .test (.bv 1)) (keepT (.bv 2)) .unit) .unit :=
  .case (.op .bv) (.let₁ (.op .bv) .unit) .unit

/-- `let (a, b) = pp(x) in …` is a source witness, read at the projections. -/
theorem destr_src : DispSrc (false : Bool) oneAtom .unit destr :=
  .pureLet₂ LOp.pp pp_pure pp_prod pp_trg xF destr_body_typed explicitB_src

theorem swapped_src : DispSrc (false : Bool) oneAtom .unit swapped :=
  .pureLet₂ LOp.pp pp_pure pp_prod pp_trg xF swapped_body_typed explicitA_src

/-- **Destructuring is native equality with the explicit projections.** -/
theorem destr_explicit : Equiv (false : Bool) Γ₀ oneAtom destr explicitB .unit :=
  DispSrcProofs.let₂_call LOp.pp pp_pure pp_prod pp_trg xF destr_body_typed

theorem swapped_explicit : Equiv (false : Bool) Γ₀ oneAtom swapped explicitA .unit :=
  DispSrcProofs.let₂_call LOp.pp pp_pure pp_prod pp_trg xF swapped_body_typed

/-- **Completeness** for the two destructuring programs. -/
theorem complete (d₁ : Derivation LOp Γ₀ oneAtom destr .unit) (d₂ : Derivation LOp Γ₀ oneAtom swapped .unit) :
    AbortEquiv (false : Bool) Γ₀ oneAtom destr swapped .unit ↔ ValidAt false d₁ d₂ :=
  DispSrcProofs.dispSrc_iff pureSum d₁ d₂ destr_src swapped_src

end Source

section Sep

abbrev in0 : CVal Unit LOp (.base ()) := (Code.input 0 : Code LOp)
@[expose] noncomputable def env1 : BoundEnv (CVal Unit LOp) oneAtom := BoundEnv.snoc (fun i => i.elim0) in0
theorem env1_separated : Separated env1 := fun i j _ _ _ _ _ => Subsingleton.elim i j

abbrev uval : CVal Unit LOp (.unit : Ty Unit) := PUnit.unit
/-- `env1` under the test's `inl ()` branch. -/
@[expose] noncomputable def env1u : BoundEnv (CVal Unit LOp) (oneAtom.snoc .unit) := env1.snoc uval

/-- Under a choice where `test(a)` takes `inl`, the explicit program sends `keep` on `v`. -/
theorem run_explicit (ch : Choice Unit LOp)
    (hv : (choiceModel false ch).eval LOp.test ((fstF xF).eval env1) =
      pure (cast (congrArg (CVal Unit LOp) test_trg.symm) (Sum.inl PUnit.unit)))
    (v : Free LOp (false : Bool) (oneAtom.snoc .unit) (.base ())) :
    mrun (choiceModel false ch) (.case (opDerivation test_trg (fstF xF).derivation)
      (.let₁ (.op (f := LOp.keep) v.derivation) (Derivation.unit (Φ := LOp) (Γ := Γ₀) (β := (oneAtom.snoc .unit).snoc .unit)))
      (Derivation.unit (Φ := LOp) (Γ := Γ₀) (β := oneAtom.snoc .unit))) env1 =
      (pending LOp.keep (v.eval env1u) >>= fun y => mrun (choiceModel false ch)
        (Derivation.unit (Φ := LOp) (Γ := Γ₀) (β := (oneAtom.snoc .unit).snoc .unit)) (env1u.snoc y)) :=
  (FreeReqProofs.mrun_query_inlF test_trg (fstF xF) _ _ env1 hv).trans
    (FreeReqProofs.mrun_req keep_eff v.derivation _ _ (FreeReqProofs.mrun_free ch v _))

/-- **Swapped projections separate.** -/
theorem swapped_separates (d₁ : Derivation LOp Γ₀ oneAtom destr .unit)
    (d₂ : Derivation LOp Γ₀ oneAtom swapped .unit) : ¬ ValidAt false d₁ d₂ := by
  intro h
  let ch := SumPayloadProofs.pinChoice SumPayloadProofs.leftChoice LOp.test (encode ((fstF xF).eval env1))
    (cast (congrArg (CVal Unit LOp) test_trg.symm) (Sum.inl PUnit.unit) : CVal Unit LOp (instrTrg (τ := Ty Unit) LOp.test))
  have htot : ChoiceTotal false ch := AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _
  have hv := SumPayloadProofs.eval_choice_sum (ch := ch) test_pure id _ (SumPayloadProofs.pinChoice_self _ _ _ _)
  let DB : Derivation LOp Γ₀ oneAtom explicitB .unit := .case (opDerivation test_trg (fstF xF).derivation)
      (.let₁ (.op (f := LOp.keep) (sndF xU).derivation) (Derivation.unit (Φ := LOp) (Γ := Γ₀) (β := (oneAtom.snoc .unit).snoc .unit)))
      (Derivation.unit (Φ := LOp) (Γ := Γ₀) (β := oneAtom.snoc .unit))
  let DA : Derivation LOp Γ₀ oneAtom explicitA .unit := .case (opDerivation test_trg (fstF xF).derivation)
      (.let₁ (.op (f := LOp.keep) (fstF xU).derivation) (Derivation.unit (Φ := LOp) (Γ := Γ₀) (β := (oneAtom.snoc .unit).snoc .unit)))
      (Derivation.unit (Φ := LOp) (Γ := Γ₀) (β := oneAtom.snoc .unit))
  have run := SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h env1
  have r₁ := ReplyQueryProofs.choiceRuns_of_abortEquiv DB d₁ (.equiv destr_explicit.symm) ch htot env1 env1_separated
  have r₂ := ReplyQueryProofs.choiceRuns_of_abortEquiv d₂ DA (.equiv swapped_explicit) ch htot env1 env1_separated
  have eB := run_explicit ch hv (sndF xU)
  have eA := run_explicit ch hv (fstF xU)
  obtain ⟨-, hx⟩ := ClosureProofs.heads (eB.symm.trans (r₁.trans (run.trans (r₂.trans eA))))
  have e := eq_of_heq hx
  change Code.app LOp.pp (.inr _) = Code.app LOp.pp (.inl _) at e
  cases e

theorem swapped_separates_native : ¬ AbortEquiv (false : Bool) Γ₀ oneAtom destr swapped .unit := by
  intro hab
  obtain ⟨d₁⟩ := Derivation.ofHasType (.let₂ (.op .bv) destr_body_typed : HasType LOp Γ₀ oneAtom destr .unit)
  obtain ⟨d₂⟩ := Derivation.ofHasType (.let₂ (.op .bv) swapped_body_typed : HasType LOp Γ₀ oneAtom swapped .unit)
  exact swapped_separates d₁ d₂ (validAt_of_abortEquiv _ _ hab)

end Sep

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PureLet2Example.ExampleProofs
