module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave

/-! # Proofs for a lookup on each side of a request -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)
open SumPayloadProofs (pinChoice leftChoice)
open ReplyQuery.Example

theorem pureSum : PureSum (α := Unit) (Φ := AskOp) false := by
  intro f hf
  cases f with
  | ask => cases hf
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | send => cases hf

theorem ask_effectful : ¬ IsPure (false : Bool) AskOp.ask := fun h => by cases h
theorem send_effectful : ¬ IsPure (false : Bool) AskOp.send := fun h => by cases h
theorem find_pure : IsPure (false : Bool) AskOp.find := rfl
theorem find_not_prod : ¬ ProdTy (instrTrg (τ := Ty Unit) AskOp.find) := id

abbrev five : CVal Unit AskOp ansTy := Sum.inl (Code.input 5 : Code AskOp)
abbrev six : CVal Unit AskOp ansTy := Sum.inl (Code.input 6 : Code AskOp)
abbrev one : CVal Unit AskOp (.base ()) := (Code.input 1 : Code AskOp)

/-- `find` returns payload `input 5` on key `input 1` and `input 6` on key
`input 0`. -/
noncomputable def ch : Choice Unit AskOp :=
  pinChoice (pinChoice leftChoice AskOp.find (Code.input 1) five)
    AskOp.find (Code.input 0) six

theorem ch_total : ChoiceTotal false ch :=
  fun g hg _ => SumPayloadProofs.pinChoice_total
    (SumPayloadProofs.pinChoice_total (SumPayloadProofs.leftChoice_total pureSum) _ _ _) _ _ _ g hg

theorem find_one : (choiceModel false ch).eval AskOp.find (Code.input 1 : Code AskOp) =
    pure five :=
  SumPayloadProofs.eval_choice_sum find_pure find_not_prod _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.2)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

theorem find_zero : (choiceModel false ch).eval AskOp.find (Code.input 0 : Code AskOp) =
    pure six :=
  SumPayloadProofs.eval_choice_sum find_pure find_not_prod _ (SumPayloadProofs.pinChoice_self _ _ _ _)

private theorem pending_inj {x y : CVal Unit AskOp (instrSrc (τ := Ty Unit) AskOp.send)}
    (h : pending (α := Unit) AskOp.send x = pending AskOp.send y) : x = y := by
  have mine := (MixedProofs.mem_pending (f := AskOp.send) (x := x) (r := .error ⟨AskOp.send, x⟩)
    (w := 1)).mpr (.inl ⟨rfl, rfl⟩)
  rw [h] at mine
  rcases MixedProofs.mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · exact eq_of_heq (CCall.mk.inj (Except.error.inj hc)).2
  · cases hc

private theorem send_run {n : Nat} {Δ : BoundCtx (Ty Unit) n}
    (σ : BoundEnv (CVal Unit AskOp) Δ) (j : Fin n) (hj : Δ.get j = .base ()) :
    mrun (choiceModel false ch) (sendDerivation j hj) σ =
      pending (α := Unit) AskOp.send (cast (congrArg (CVal Unit AskOp) hj) (σ j)) := by
  change (mrun _ (varDerivation j hj) σ >>= (choiceModel false ch).eval AskOp.send) = _
  rw [SumPayloadProofs.mrun_var j hj σ]
  erw [pure_bind]
  exact SumPayloadProofs.eval_choice_effectful send_effectful _

private theorem case_run {n : Nat} {Δ : BoundCtx (Ty Unit) n} {l r : Tm Empty AskOp (n + 1)}
    {C : Ty Unit} (j : Fin n) (hj : Δ.get j = ansTy)
    (dl : Derivation AskOp Γ₀ (Δ.snoc (.base ())) l C) (dr : Derivation AskOp Γ₀ (Δ.snoc .unit) r C)
    (σ : BoundEnv (CVal Unit AskOp) Δ) {a : Code AskOp}
    (ha : cast (congrArg (CVal Unit AskOp) hj) (σ j) = Sum.inl a) :
    mrun (choiceModel false ch) (.case (varDerivation j hj) dl dr) σ =
      mrun (choiceModel false ch) dl (σ.snoc a) :=
  SumPayloadProofs.mrun_case_inl dl dr ((SumPayloadProofs.mrun_var j hj σ).trans (congrArg pure ha))


private theorem mrun_let₁ {M : Isotope.Semantics.InstructionModel (CVal Unit AskOp) AskOp
      (CObs Unit AskOp)} {n : Nat} {Δ : BoundCtx (Ty Unit) n} {a : Tm Empty AskOp n}
    {b : Tm Empty AskOp (n + 1)} {A B : Ty Unit} (da : Derivation AskOp Γ₀ Δ a A)
    (db : Derivation AskOp Γ₀ (Δ.snoc A) b B) (ρ : BoundEnv (CVal Unit AskOp) Δ) :
    mrun M (.let₁ da db) ρ = (mrun M da ρ >>= fun x => mrun M db (ρ.snoc x)) := rfl

/-- The input `x = input 0`. -/
noncomputable def env : BoundEnv (CVal Unit AskOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit AskOp (.base ()))

/-- The early lookup answers `input 6`, then the request is pending. -/
private theorem interleave_run {body : Tm Empty AskOp 4}
    (d : Derivation AskOp Γ₀ bodyCtx body .unit) :
    mrun (choiceModel false ch) (interleaveDerivation findX AskOp.ask askArg findReply d) env =
      (pending AskOp.ask ((Free.ofSymbol (Φ := AskOp) (pe := false)
          (askArg.rename (BoundCtx.Renaming.succ oneAtom ansTy))).eval
          (env.snoc six)) >>= fun y =>
        mrun (choiceModel false ch)
          (.let₁ (.op (f := AskOp.find) (findReply.arg.rename
            ((BoundCtx.Renaming.succ oneAtom ansTy).up (.base ()))).derivation) d)
          ((env.snoc six).snoc y)) := by
  refine (mrun_let₁ _ _ env).trans ?_
  have early : mrun (choiceModel false ch) (.op (f := AskOp.find) findX.arg.derivation) env =
      pure six := by
    change (mrun _ findX.arg.derivation env >>= (choiceModel false ch).eval AskOp.find) = _
    rw [SumPayloadProofs.mrun_symbol (pe := false)]
    erw [pure_bind]
    exact find_zero
  erw [early, pure_bind]
  exact ReplyQueryProofs.mrun_request ask_effectful _ _ _

/-- After the reply `input 1`, the late lookup `find(r)` answers `input 5`. -/
private theorem late_run {body : Tm Empty AskOp 4} (d : Derivation AskOp Γ₀ bodyCtx body .unit) :
    mrun (choiceModel false ch)
      (.let₁ (.op (f := AskOp.find) (findReply.arg.rename
        ((BoundCtx.Renaming.succ oneAtom ansTy).up (.base ()))).derivation) d)
      ((env.snoc six).snoc one) =
    mrun (choiceModel false ch) d
      (((env.snoc six).snoc
        one).snoc five) := by
  change ((mrun _ (findReply.arg.rename _).derivation _ >>= (choiceModel false ch).eval AskOp.find) >>=
    fun y => mrun _ d (BoundEnv.snoc _ y)) = _
  rw [SumPayloadProofs.mrun_symbol (pe := false)]
  erw [pure_bind]
  exact (congrArg (fun m => m >>= fun y => mrun (choiceModel false ch) d
    (((env.snoc six).snoc one).snoc y)) find_one).trans (pure_bind _ _)

/-- With the late lookup keyed on the reply, sending the late payload is
separated from sending the early payload. -/
theorem late_ne_early :
    ¬ ValidAt false (interleaveDerivation findX AskOp.ask askArg findReply sendLateDerivation)
      (interleaveDerivation findX AskOp.ask askArg findReply sendEarlyDerivation) := by
  intro h
  have whole := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  rw [interleave_run, interleave_run] at whole
  have cont := ReplyQueryProofs.pending_cancel whole one
  rw [late_run, late_run] at cont
  let σ : BoundEnv (CVal Unit AskOp) bodyCtx := ((env.snoc six).snoc one).snoc five
  have late := (case_run (Δ := bodyCtx) 0 rfl (sendDerivation 0 rfl) .unit σ (a := Code.input 5)
    rfl).trans (send_run (Δ := bodyCtx.snoc (.base ())) _ 0 rfl)
  have early := (case_run (Δ := bodyCtx) 2 rfl (sendDerivation 0 rfl) .unit σ (a := Code.input 6)
    rfl).trans (send_run (Δ := bodyCtx.snoc (.base ())) _ 0 rfl)
  have codes := pending_inj (late.symm.trans (cont.trans early))
  cases codes

theorem findInput_typed : HasType AskOp Γ₀ afterAsk (.op AskOp.find (.bv 1)) ansTy :=
  (Derivation.op (f := AskOp.find) (varDerivation (Φ := AskOp) (Δ := afterAsk) 1 rfl) :
    Derivation AskOp Γ₀ afterAsk _ ansTy).toHasType

theorem findInput_pure : Pure (false : Bool) (.op AskOp.find (.bv 1) : Tm Empty AskOp 2) :=
  .op find_pure .bv

/-- The late `find(x)` repeats the early key across the request: either
answer gives natively equal programs. -/
theorem dup_equiv :
    AbortEquiv false Γ₀ oneAtom (interleave findX AskOp.ask askArg findInput sendEarly)
      (interleave findX AskOp.ask askArg findInput sendLate) .unit := by
  have te := (Derivation.op (f := AskOp.ask) askArg.derivation :
    Derivation AskOp Γ₀ oneAtom _ _).toHasType
  have normEarly := InterleaveProofs.interleave_normal findX AskOp.ask askArg findInput find_pure
    sendEarlyDerivation
  have normLate := InterleaveProofs.interleave_normal findX AskOp.ask askArg findInput find_pure
    sendLateDerivation
  have dupEarly := MultiQueryProofs.let_dup findInput_pure findInput_typed
    (sendEarlyDerivation.rename (InterleaveProofs.normalRen findX AskOp.ask findInput)).toHasType
  have dupLate := MultiQueryProofs.let_dup findInput_pure findInput_typed
    (sendLateDerivation.rename (InterleaveProofs.normalRen findX AskOp.ask findInput)).toHasType
  have same : (sendEarly.rename (InterleaveProofs.normalRen findX AskOp.ask findInput).toFun).rename
      (mergeTwo 2) = (sendLate.rename
        (InterleaveProofs.normalRen findX AskOp.ask findInput).toFun).rename (mergeTwo 2) := rfl
  rw [same] at dupEarly
  exact .equiv ((normEarly.trans (Equiv.let₁ (.refl te) dupEarly)).trans
    ((normLate.trans (Equiv.let₁ (.refl te) dupLate)).symm))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Example.ExampleProofs
