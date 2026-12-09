module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Open.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Open

/-! # Proofs for an earlier compound input -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.OpenExample.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

theorem look_pure : IsPure (false : Bool) CpOp.look := rfl
theorem keep_eff : ¬ IsPure (false : Bool) CpOp.keep := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := CpOp) false := by
  intro f hf
  cases f with
  | look => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | keep => cases hf

/-- `y, b, a`: the context of the shape `(a, b)` of `p`, after `p` is moved
past `y`. -/
abbrev opened : BoundCtx (Ty Unit) 3 := ((BoundCtx.nil.snoc (.base ())).snoc (.base ())).snoc (.base ())

abbrev shP : Shape (Ty.product (.base ()) (.base ()) : Ty Unit) := .pair (.atom ()) (.atom ())

section Typing

variable {n : Nat} {Γ : BoundCtx (Ty Unit) n}

theorem keepTyped (i : Fin n) (h : Γ.get i = .base ()) : HasType CpOp Γ₀ Γ (keepT i) .unit :=
  .let₁ (ControlLeavesProofs.reqTyped CpOp.keep (.var i () h)) .unit

theorem pick_typed (i : Fin 5) (hi : (((inputs.snoc (.base ())).snoc (.base ())).snoc (.base ())).get i = .base ()) :
    HasType CpOp Γ₀ inputs (pickWith i) .unit :=
  .let₂ .bv (.case (opDerivation look_trg
      (Symbol.var 0 () rfl : Symbol ((inputs.snoc (.base ())).snoc (.base ())) (.base ())).derivation).toHasType
    (keepTyped i hi) (keepTyped (Γ := ((inputs.snoc (.base ())).snoc (.base ())).snoc .unit) 3 rfl))

end Typing

/-- Moving `p` past `y` and opening it at `(a, b)`. -/
theorem open_pick : shP.open (removeSlot inputs 1) (pick.rename (exchangeFun inputs 1)) =
    (.let₂ (.pair (.bv 0) (.bv 1)) (.case (.op .look (.bv 0)) (keepT 2) (keepT 5)) : Tm Empty CpOp 3) := rfl

theorem open_pickB : shP.open (removeSlot inputs 1) (pickB.rename (exchangeFun inputs 1)) =
    (.let₂ (.pair (.bv 0) (.bv 1)) (.case (.op .look (.bv 0)) (keepT 1) (keepT 5)) : Tm Empty CpOp 3) := rfl

theorem keepSrc {n : Nat} {Γ : BoundCtx (Ty Unit) n} (i : Fin n) (hi : Γ.get i = .base ()) :
    ShapeSrc (false : Bool) Γ .unit (keepT i) :=
  .req CpOp.keep (.var i () hi) keep_eff .unit (fun sh => by
    cases sh
    exact .ret .unit .unit trivial)

theorem caseTyped {n : Nat} {Γ : BoundCtx (Ty Unit) n} (i : Fin n) (hi : Γ.get i = .base ())
    (j : Fin (n + 1)) (hj : (Γ.snoc (.base ())).get j = .base ())
    (k : Fin (n + 1)) (hk : (Γ.snoc .unit).get k = .base ()) :
    HasType CpOp Γ₀ Γ (.case (.op .look (.bv i)) (keepT j) (keepT k)) .unit :=
  .case (opDerivation look_trg (Symbol.var i () hi).derivation).toHasType (keepTyped j hj) (keepTyped k hk)

/-- The opening at `(a, b)` is in the fragment: the built pair is
destructured by beta steps, `b` keys `look`, and the kept atom is a request
argument. `j` is the kept slot over `y, b', a', a, b, z`, `j₁` over
`y, b', a', b, z` and `j₂` over `y, b', a', z`. -/
theorem opened_src (j : Fin 6) (hj : ((((opened.snoc (.base ())).snoc (.base ())).snoc (.base ()))).get j = .base ())
    (j₁ : Fin 5) (hj₁ : (((opened.snoc (.base ())).snoc (.base ()))).get j₁ = .base ())
    (j₂ : Fin 4) (hj₂ : (opened.snoc (.base ())).get j₂ = .base ())
    (e₁ : (Tm.let₁ (Tm.lift (.bv 1)) (.case (.op .look (.bv 0)) (keepT j) (keepT 5)) : Tm Empty CpOp 4).instantiate
      (.bv 0) = .let₁ (.bv 1) (.case (.op .look (.bv 0)) (keepT j₁) (keepT 4)))
    (e₂ : (Tm.case (.op .look (.bv 0)) (keepT j₁) (keepT 4) : Tm Empty CpOp 4).instantiate (.bv 1) =
      .case (.op .look (.bv 1)) (keepT j₂) (keepT 3)) :
    ShapeSrc (false : Bool) opened .unit
      (.let₂ (.pair (.bv 0) (.bv 1)) (.case (.op .look (.bv 0)) (keepT j) (keepT 5))) := by
  have hK : HasType CpOp Γ₀ ((opened.snoc (.base ())).snoc (.base ()))
      (.case (.op .look (.bv 0)) (keepT j) (keepT 5)) .unit := caseTyped 0 rfl j hj 5 rfl
  refine .pairLet (A := .base ()) (B := .base ()) (.bv : HasType CpOp Γ₀ opened (.bv 0) (.base ()))
    (.bv : HasType CpOp Γ₀ opened (.bv 1) (.base ())) hK ?_
  refine .beta (A := .base ()) .bv (.bv : HasType CpOp Γ₀ opened (.bv 0) (.base ()))
    (.let₁ (.bv : HasType CpOp Γ₀ (opened.snoc (.base ())) (.bv 2) (.base ())) hK) ?_
  rw [e₁]
  refine .beta (A := .base ()) .bv (.bv : HasType CpOp Γ₀ opened (.bv 1) (.base ()))
    (caseTyped 0 rfl j₁ hj₁ 4 rfl) ?_
  rw [e₂]
  exact .case CpOp.look (Symbol.var 1 () rfl : Symbol opened (.base ())) look_trg look_pure
    (keepSrc j₂ hj₂) (keepSrc (Γ := opened.snoc .unit) 3 rfl)

/-- **The compound input is opened.** `p` is moved past `y` and opened at
its only shape `(a, b)`; both programs are then in the fragment. -/
theorem pick_pair : OpenPair (false : Bool) inputs .unit pick pickB := by
  refine .slot 1 rfl (pick_typed 2 rfl) (pick_typed 1 rfl) (fun s => ?_)
  cases s with
  | pair s₁ s₂ =>
    cases s₁
    cases s₂
    show OpenPair false opened .unit (shP.open (removeSlot inputs 1) (pick.rename (exchangeFun inputs 1)))
      (shP.open (removeSlot inputs 1) (pickB.rename (exchangeFun inputs 1)))
    rw [open_pick, open_pickB]
    exact .base (opened_src 2 rfl 2 rfl 1 rfl rfl rfl) (opened_src 1 rfl 1 rfl 2 rfl rfl rfl)

/-- **Completeness for the opened compound input.** -/
theorem complete (d₁ : Derivation CpOp Γ₀ inputs pick .unit) (d₂ : Derivation CpOp Γ₀ inputs pickB .unit) :
    AbortEquiv false Γ₀ inputs pick pickB .unit ↔ ValidAt false d₁ d₂ :=
  ShapeTreeProofs.pair_iff pureSum pick_pair d₁ d₂

/-- **An uninhabited input.** A slot of type `empty` has no shape: any two
typed programs over it are compared by the opening alone. -/
theorem dead_pair : OpenPair (false : Bool) deadInputs .unit deadKeep deadUnit :=
  .slot 1 rfl (keepTyped (Γ := deadInputs) 0 rfl) .unit (fun s => nomatch s)

theorem dead_complete (d₁ : Derivation CpOp Γ₀ deadInputs deadKeep .unit)
    (d₂ : Derivation CpOp Γ₀ deadInputs deadUnit .unit) :
    AbortEquiv false Γ₀ deadInputs deadKeep deadUnit .unit ↔ ValidAt false d₁ d₂ :=
  ShapeTreeProofs.pair_iff pureSum dead_pair d₁ d₂

section Runs

abbrev ci (k : Nat) : CVal Unit CpOp (.base ()) := (Code.input k : Code CpOp)

/-- `y, b', a'` read as `input 0, 1, 2`: `p` holds `(input 2, input 1)`. -/
noncomputable def env3 : BoundEnv (CVal Unit CpOp) opened :=
  ((BoundEnv.snoc (fun i => i.elim0) (ci 0) : BoundEnv (CVal Unit CpOp) (BoundCtx.nil.snoc (.base ()))).snoc
    (ci 1)).snoc (ci 2)

theorem env3_separated : Separated env3 := by
  intro i j a b hi hj h
  have hh : HEq (env3 i) (env3 j) := (cast_heq _ _).symm.trans ((heq_of_eq h).trans (cast_heq _ _))
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | (exfalso; exact absurd (Code.input.inj (eq_of_heq hh)) (by decide))

/-- `look(input 1) = inl (input 9)`. -/
noncomputable def ch : Choice Unit CpOp :=
  SumPayloadProofs.pinChoice SumPayloadProofs.leftChoice CpOp.look (Code.input 1) (Sum.inl (ci 9))

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _

private theorem pending_arg_inj {X : Type} {f : CpOp}
    {x y : CVal Unit CpOp (instrSrc (τ := Ty Unit) f)}
    {k l : CVal Unit CpOp (instrTrg (τ := Ty Unit) f) → CObs Unit CpOp X}
    (h : (pending f x >>= k) = (pending f y >>= l)) : x = y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨f, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact eq_of_heq (CCall.mk.inj (Except.error.inj mine)).2

/-- The opening reduces natively to its test on `look(b')`. -/
theorem red (j : Fin 6) (hj : ((((opened.snoc (.base ())).snoc (.base ())).snoc (.base ()))).get j = .base ())
    (j₁ : Fin 5) (hj₁ : (((opened.snoc (.base ())).snoc (.base ()))).get j₁ = .base ())
    (j₂ : Fin 4)
    (e₁ : (Tm.let₁ (.bv 2) (.case (.op .look (.bv 0)) (keepT j) (keepT 5)) : Tm Empty CpOp 4).instantiate
      (.bv 0) = .let₁ (.bv 1) (.case (.op .look (.bv 0)) (keepT j₁) (keepT 4)))
    (e₂ : (Tm.case (.op .look (.bv 0)) (keepT j₁) (keepT 4) : Tm Empty CpOp 4).instantiate (.bv 1) =
      .case (.op .look (.bv 1)) (keepT j₂) (keepT 3)) :
    Equiv false Γ₀ opened (.let₂ (.pair (.bv 0) (.bv 1)) (.case (.op .look (.bv 0)) (keepT j) (keepT 5)))
      (.case (.op .look (.bv 1)) (keepT j₂) (keepT 3)) .unit := by
  have hK : HasType CpOp Γ₀ ((opened.snoc (.base ())).snoc (.base ()))
      (.case (.op .look (.bv 0)) (keepT j) (keepT 5)) .unit := caseTyped 0 rfl j hj 5 rfl
  have b0 : HasType CpOp Γ₀ opened (.bv 0) (.base ()) := .bv
  have b1 : HasType CpOp Γ₀ opened (.bv 1) (.base ()) := .bv
  refine (Equiv.pairBeta b0 b1 hK).trans ?_
  have s₁ := Equiv.letBeta (pureEff := false) .bv b0
    (.let₁ (.bv : HasType CpOp Γ₀ (opened.snoc (.base ())) (.bv 2) (.base ())) hK)
  rw [e₁] at s₁
  have s₂ := Equiv.letBeta (pureEff := false) .bv b1 (caseTyped 0 rfl j₁ hj₁ 4 rfl)
  rw [e₂] at s₂
  exact s₁.trans s₂

/-- **Changing the chosen component separates.** At `p = (input 2, input 1)`
and `y = input 0`, with `look(input 1) = inl`, `pick` keeps `input 2` and
`pickB` keeps `input 1`. The runs at the original inputs are read through the
exchange and the opening at `(a, b)` (`mrun_open_pull`). -/
theorem pick_separates (d₁ : Derivation CpOp Γ₀ inputs pick .unit) (d₂ : Derivation CpOp Γ₀ inputs pickB .unit) :
    ¬ ValidAt false d₁ d₂ := by
  intro h
  have runs := fun ρ => SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h ρ
  let dt := d₁.rename (exchange inputs 1)
  let du := d₂.rename (exchange inputs 1)
  let dot : Derivation CpOp Γ₀ opened (shP.open (removeSlot inputs 1) (pick.rename (exchangeFun inputs 1))) .unit :=
    Classical.choice (Derivation.ofHasType (shP.open_typed dt.toHasType))
  let dou : Derivation CpOp Γ₀ opened (shP.open (removeSlot inputs 1) (pickB.rename (exchangeFun inputs 1))) .unit :=
    Classical.choice (Derivation.ofHasType (shP.open_typed du.toHasType))
  have r₁ := ShapeReplyProofs.mrun_open_pull ch_total shP dt dot env3 env3_separated
  have r₂ := ShapeReplyProofs.mrun_open_pull ch_total shP du dou env3 env3_separated
  have run := (r₁.trans (ShapeTreeProofs.mrun_rename_pull d₁ (exchange inputs 1) _)).trans
    ((runs _).trans (r₂.trans (ShapeTreeProofs.mrun_rename_pull d₂ (exchange inputs 1) _)).symm)
  let dR : Derivation CpOp Γ₀ (opened.snoc .unit) (keepT 3) .unit :=
    Classical.choice (Derivation.ofHasType (keepTyped (Γ := opened.snoc .unit) 3 rfl))
  let dU : Derivation CpOp Γ₀ ((opened.snoc (.base ())).snoc .unit) .unit .unit := .unit
  let dl₁ : Derivation CpOp Γ₀ (opened.snoc (.base ())) (keepT 1) .unit :=
    .let₁ (.op (f := CpOp.keep) (Symbol.var 1 () rfl : Symbol (opened.snoc (.base ())) (.base ())).derivation) dU
  let dl₂ : Derivation CpOp Γ₀ (opened.snoc (.base ())) (keepT 2) .unit :=
    .let₁ (.op (f := CpOp.keep) (Symbol.var 2 () rfl : Symbol (opened.snoc (.base ())) (.base ())).derivation) dU
  let n₁ : Derivation CpOp Γ₀ opened (.case (.op .look (.bv 1)) (keepT 1) (keepT 3)) .unit :=
    .case (opDerivation look_trg (Symbol.var 1 () rfl : Symbol opened (.base ())).derivation) dl₁ dR
  let n₂ : Derivation CpOp Γ₀ opened (.case (.op .look (.bv 1)) (keepT 2) (keepT 3)) .unit :=
    .case (opDerivation look_trg (Symbol.var 1 () rfl : Symbol opened (.base ())).derivation) dl₂ dR
  have e1 := ReplyQueryProofs.choiceRuns_of_abortEquiv n₁ dot
    (.equiv (by rw [open_pick]; exact (red 2 rfl 2 rfl 1 rfl rfl).symm)) ch ch_total env3 env3_separated
  have e2 := ReplyQueryProofs.choiceRuns_of_abortEquiv dou n₂
    (.equiv (by rw [open_pickB]; exact red 1 rfl 1 rfl 2 rfl rfl)) ch ch_total env3 env3_separated
  have look_b : (choiceModel false ch).eval CpOp.look
      ((Free.ofSymbol (Φ := CpOp) (pe := false) (Symbol.var 1 () rfl : Symbol opened (.base ()))).eval env3) =
        pure (cast (congrArg (CVal Unit CpOp) look_trg.symm) (Sum.inl (ci 9))) :=
    SumPayloadProofs.eval_choice_sum rfl id _ (SumPayloadProofs.pinChoice_self _ _ _ _)
  have q₁ := (SumPayloadProofs.mrun_query_inl look_trg (Symbol.var 1 () rfl : Symbol opened (.base ()))
    dl₁ dR env3 look_b).trans (ReplyQueryProofs.mrun_request (ch := ch) keep_eff
      (Symbol.var 1 () rfl : Symbol (opened.snoc (.base ())) (.base ())) dU (env3.snoc (ci 9)))
  have q₂ := (SumPayloadProofs.mrun_query_inl look_trg (Symbol.var 1 () rfl : Symbol opened (.base ()))
    dl₂ dR env3 look_b).trans (ReplyQueryProofs.mrun_request (ch := ch) keep_eff
      (Symbol.var 2 () rfl : Symbol (opened.snoc (.base ())) (.base ())) dU (env3.snoc (ci 9)))
  have values : ci 2 = ci 1 := pending_arg_inj (q₁.symm.trans (e1.trans (run.trans (e2.trans q₂))))
  exact absurd (Code.input.inj values) (by decide)

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.OpenExample.ExampleProofs
