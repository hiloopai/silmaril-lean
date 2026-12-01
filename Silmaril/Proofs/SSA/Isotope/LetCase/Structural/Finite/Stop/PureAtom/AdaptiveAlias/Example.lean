module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias

/-! # Proofs for looking up again with the same operator -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)
open SumPayloadProofs (pinChoice leftChoice)

theorem pureSum : PureSum (α := Unit) (Φ := FindOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | send => cases hf

theorem find_pure : IsPure (false : Bool) FindOp.find := rfl

theorem payload_key_ne : findPayload 0 ≠ branchKey FindOp.find input (.base ()) := by
  intro h
  have terms := congrArg (fun q : Query FindOp (oneAtom.snoc (.base ())) =>
    (q.arg.term : Tm Empty FindOp 2)) h
  exact absurd (Tm.bv.inj terms) (by decide)

/-- `find(input 0)` finds `input 5` and `find(input 5)` finds `input 6`. -/
noncomputable def ch : Choice Unit FindOp :=
  pinChoice (pinChoice leftChoice FindOp.find (Code.input 5) (Sum.inl (Code.input 6 : Code FindOp)))
    FindOp.find (Code.input 0) (Sum.inl (Code.input 5 : Code FindOp))

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _

abbrev five : CVal Unit FindOp (.base ()) := (Code.input 5 : Code FindOp)
abbrev six : CVal Unit FindOp ansTy := Sum.inl (Code.input 6 : Code FindOp)

noncomputable def env : BoundEnv (CVal Unit FindOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit FindOp (.base ()))

theorem first_run : (choiceModel false ch).eval FindOp.find
    ((Free.ofSymbol (Φ := FindOp) (pe := false) input).eval env) =
      pure (cast (congrArg (CVal Unit FindOp) find_trg.symm) (Sum.inl (Code.input 5 : Code FindOp))) :=
  SumPayloadProofs.eval_choice_sum find_pure id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem second_run (i : Fin 1) : (choiceModel false ch).eval (findPayload i).op
    ((Free.ofSymbol (Φ := FindOp) (pe := false) (findPayload i).arg).eval (env.snoc five)) =
      pure six :=
  SumPayloadProofs.eval_choice_sum find_pure id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.2)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

private theorem pending_inj {x y : CVal Unit FindOp (instrSrc (τ := Ty Unit) FindOp.send)}
    (h : pending (α := Unit) FindOp.send x = pending FindOp.send y) : x = y := by
  have mine := (MixedProofs.mem_pending (f := FindOp.send) (x := x) (r := .error ⟨FindOp.send, x⟩)
    (w := 1)).mpr (.inl ⟨rfl, rfl⟩)
  rw [h] at mine
  rcases MixedProofs.mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · exact eq_of_heq (CCall.mk.inj (Except.error.inj hc)).2
  · cases hc

private theorem send_run {n : Nat} {Δ : BoundCtx (Ty Unit) n}
    (σ : BoundEnv (CVal Unit FindOp) Δ) (j : Fin n) (hj : Δ.get j = .base ()) :
    mrun (choiceModel false ch) (sendDerivation j hj) σ =
      pending (α := Unit) FindOp.send (cast (congrArg (CVal Unit FindOp) hj) (σ j)) := by
  change (mrun _ (varDerivation j hj) σ >>= (choiceModel false ch).eval FindOp.send) = _
  rw [SumPayloadProofs.mrun_var j hj σ]
  erw [pure_bind]
  exact SumPayloadProofs.eval_choice_effectful (fun h => by cases h) _

private theorem case_run {n : Nat} {Δ : BoundCtx (Ty Unit) n} {l r : Tm Empty FindOp (n + 1)}
    {C : Ty Unit} (j : Fin n) (hj : Δ.get j = ansTy)
    (dl : Derivation FindOp Γ₀ (Δ.snoc (.base ())) l C) (dr : Derivation FindOp Γ₀ (Δ.snoc .unit) r C)
    (σ : BoundEnv (CVal Unit FindOp) Δ) {a : Code FindOp}
    (ha : cast (congrArg (CVal Unit FindOp) hj) (σ j) = Sum.inl a) :
    mrun (choiceModel false ch) (.case (varDerivation j hj) dl dr) σ =
      mrun (choiceModel false ch) dl (σ.snoc a) :=
  SumPayloadProofs.mrun_case_inl dl dr ((SumPayloadProofs.mrun_var j hj σ).trans (congrArg pure ha))

private theorem lookup_run {b : Tm Empty FindOp 3} (d : Derivation FindOp Γ₀ leftCtx b .unit) :
    mrun (choiceModel false ch) (lookupDerivation d) env =
      mrun (choiceModel false ch) d ((env.snoc five).snoc six) :=
  (SumPayloadProofs.mrun_query_inl find_trg input _ _ env first_run).trans
    (MultiQueryProofs.mrun_bind _ findPayload (fun _ => six) second_run d)

/-- `find(a)`, keyed on the payload with the same operator, answers
independently of `find(x)` at a separated input: sending its payload is
separated from sending the first payload. -/
theorem second_ne_first :
    ¬ ValidAt false (lookupDerivation sendSecondDerivation) (lookupDerivation sendFirstDerivation) := by
  intro h
  have run := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  rw [lookup_run, lookup_run] at run
  let σ : BoundEnv (CVal Unit FindOp) leftCtx := (env.snoc five).snoc six
  have second := (case_run (Δ := leftCtx) 0 rfl (sendDerivation 0 rfl) .unit σ
    (a := Code.input 6) rfl).trans (send_run (Δ := leftCtx.snoc (.base ())) _ 0 rfl)
  have first := (case_run (Δ := leftCtx) 0 rfl (sendDerivation 2 rfl) .unit σ
    (a := Code.input 6) rfl).trans (send_run (Δ := leftCtx.snoc (.base ())) _ 2 rfl)
  have codes := pending_inj (second.symm.trans (run.trans first))
  cases codes

/-- Repeating `find(x)` exactly inside its own left branch collapses natively
to sending the first payload. -/
theorem again_equiv : AbortEquiv false Γ₀ oneAtom findAgain sendOnce .unit := by
  have te : HasType FindOp Γ₀ oneAtom (.op .find (.bv 0)) ansTy :=
    (Derivation.op (f := FindOp.find) (varDerivation (Φ := FindOp) (Δ := oneAtom) 0 rfl) :
      Derivation FindOp Γ₀ oneAtom _ ansTy).toHasType
  have tk : HasType FindOp Γ₀ leftCtx (.case (.bv 0) (.op .send (.bv 0)) .unit) .unit :=
    sendSecondDerivation.toHasType
  have collapse := AdaptiveAliasProofs.alias_collapse (pe := false) (.op find_pure .bv) te tk
    (r := .unit) .unit
  have tsend : HasType FindOp Γ₀ ((oneAtom.snoc (.base ())).snoc (.base ()))
      (.op .send (.bv 0)) .unit := (sendDerivation (Δ := (oneAtom.snoc (.base ())).snoc (.base ()))
        0 rfl).toHasType
  have tslot : HasType FindOp Γ₀ (oneAtom.snoc (.base ())) (.bv 0) (.base ()) := .bv
  have beta := (Equiv.caseBetaL (pureEff := false) tslot tsend (.unit : HasType FindOp Γ₀
    ((oneAtom.snoc (.base ())).snoc .unit) .unit .unit)).trans
    (Equiv.letBeta .bv tslot tsend)
  exact .equiv (collapse.trans (Equiv.case (.refl te) beta (.refl .unit)))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Example.ExampleProofs
