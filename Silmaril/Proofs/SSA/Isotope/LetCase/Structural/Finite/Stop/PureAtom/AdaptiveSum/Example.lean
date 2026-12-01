module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSum.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSum

/-! # Proofs for looking up the payload of a lookup -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSum.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)
open SumPayloadProofs (pinChoice leftChoice)

theorem pureSum : PureSum (α := Unit) (Φ := LookOp) false := by
  intro f hf
  cases f with
  | send => cases hf
  | _ => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))

theorem find_pure : IsPure (false : Bool) LookOp.find := rfl

theorem look_good : LookOp.look ≠ LookOp.find ∧ IsPure (false : Bool) LookOp.look ∧
    ¬ ProdTy (instrTrg (τ := Ty Unit) LookOp.look) := ⟨(fun h => by cases h), rfl, id⟩

/-- `find` finds `input 5` on key `input 0`; `look` finds `input 6` on key
`input 5`. -/
noncomputable def ch : Choice Unit LookOp :=
  pinChoice (pinChoice leftChoice LookOp.look (Code.input 5) (Sum.inl (Code.input 6 : Code LookOp)))
    LookOp.find (Code.input 0) (Sum.inl (Code.input 5 : Code LookOp))

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _

abbrev five : CVal Unit LookOp (.base ()) := (Code.input 5 : Code LookOp)
abbrev six : CVal Unit LookOp ansTy := Sum.inl (Code.input 6 : Code LookOp)

noncomputable def env : BoundEnv (CVal Unit LookOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit LookOp (.base ()))

theorem find_run : (choiceModel false ch).eval LookOp.find
    ((Free.ofSymbol (Φ := LookOp) (pe := false) input).eval env) =
      pure (cast (congrArg (CVal Unit LookOp) find_trg.symm) (Sum.inl (Code.input 5 : Code LookOp))) :=
  SumPayloadProofs.eval_choice_sum find_pure id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem look_run (i : Fin 1) : (choiceModel false ch).eval (lookPayload i).op
    ((Free.ofSymbol (Φ := LookOp) (pe := false) (lookPayload i).arg).eval
      (env.snoc five)) =
      pure (Sum.inl (Code.input 6 : Code LookOp)) :=
  SumPayloadProofs.eval_choice_sum look_good.2.1 look_good.2.2 _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.1)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

private theorem pending_inj {x y : CVal Unit LookOp (instrSrc (τ := Ty Unit) LookOp.send)}
    (h : pending (α := Unit) LookOp.send x = pending LookOp.send y) : x = y := by
  have mine := (MixedProofs.mem_pending (f := LookOp.send) (x := x) (r := .error ⟨LookOp.send, x⟩)
    (w := 1)).mpr (.inl ⟨rfl, rfl⟩)
  rw [h] at mine
  rcases MixedProofs.mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · exact eq_of_heq (CCall.mk.inj (Except.error.inj hc)).2
  · cases hc

private theorem send_run {n : Nat} {Δ : BoundCtx (Ty Unit) n}
    (σ : BoundEnv (CVal Unit LookOp) Δ) (j : Fin n) (hj : Δ.get j = .base ()) :
    mrun (choiceModel false ch) (sendDerivation j hj) σ =
      pending (α := Unit) LookOp.send (cast (congrArg (CVal Unit LookOp) hj) (σ j)) := by
  change (mrun _ (varDerivation j hj) σ >>= (choiceModel false ch).eval LookOp.send) = _
  rw [SumPayloadProofs.mrun_var j hj σ]
  erw [pure_bind]
  exact SumPayloadProofs.eval_choice_effectful (fun h => by cases h) _

private theorem case_run {n : Nat} {Δ : BoundCtx (Ty Unit) n} {l r : Tm Empty LookOp (n + 1)}
    {C : Ty Unit} (j : Fin n) (hj : Δ.get j = ansTy)
    (dl : Derivation LookOp Γ₀ (Δ.snoc (.base ())) l C) (dr : Derivation LookOp Γ₀ (Δ.snoc .unit) r C)
    (σ : BoundEnv (CVal Unit LookOp) Δ) {a : Code LookOp}
    (ha : cast (congrArg (CVal Unit LookOp) hj) (σ j) = Sum.inl a) :
    mrun (choiceModel false ch) (.case (varDerivation j hj) dl dr) σ =
      mrun (choiceModel false ch) dl (σ.snoc a) :=
  SumPayloadProofs.mrun_case_inl dl dr ((SumPayloadProofs.mrun_var j hj σ).trans (congrArg pure ha))

/-- Running the whole program reaches the left body at `a = input 5` and
`look`'s answer `inl (input 6)`. -/
private theorem lookup_run {b : Tm Empty LookOp 3} (d : Derivation LookOp Γ₀ leftCtx b .unit) :
    mrun (choiceModel false ch) (lookupDerivation d) env =
      mrun (choiceModel false ch) d
        ((env.snoc five).snoc
          (Sum.inl (Code.input 6 : Code LookOp) : CVal Unit LookOp ansTy)) :=
  (SumPayloadProofs.mrun_query_inl find_trg input _ _ env find_run).trans
    (MultiQueryProofs.mrun_bind _ lookPayload (fun _ => Sum.inl (Code.input 6 : Code LookOp))
      look_run d)

/-- Sending `look`'s payload is separated from sending `find`'s payload: the
second lookup is keyed on the first payload and answers differently. -/
theorem looked_ne_found :
    ¬ ValidAt false (lookupDerivation sendLookedDerivation) (lookupDerivation sendFoundDerivation) := by
  intro h
  have run := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  rw [lookup_run, lookup_run] at run
  let σ : BoundEnv (CVal Unit LookOp) leftCtx := (env.snoc five).snoc six
  have looked := (case_run (Δ := leftCtx) 0 rfl (sendDerivation 0 rfl) .unit σ
    (a := Code.input 6) rfl).trans (send_run (Δ := leftCtx.snoc (.base ())) _ 0 rfl)
  have found := (case_run (Δ := leftCtx) 0 rfl (sendDerivation 2 rfl) .unit σ
    (a := Code.input 6) rfl).trans (send_run (Δ := leftCtx.snoc (.base ())) _ 2 rfl)
  have codes := pending_inj (looked.symm.trans (run.trans found))
  cases codes

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSum.Example.ExampleProofs
