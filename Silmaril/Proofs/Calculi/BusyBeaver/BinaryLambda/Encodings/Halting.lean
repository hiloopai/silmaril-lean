module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Encodings.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Encodings.Data
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Encodings.Reduction

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Encodings.Proofs

open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Relation (ReflTransGen)

private abbrev neutral (name : Nat) (a b : CSLibTerm) : CSLibTerm :=
  ((fvar name).app a).app b

private theorem neutral_step {name : Nat} {a b result : CSLibTerm}
    (step : FullBeta (neutral name a b) result) :
    (∃ a', FullBeta a a' ∧ result = neutral name a' b) ∨
    (∃ b', FullBeta b b' ∧ result = neutral name a b') := by
  cases step with
  | base step => cases step
  | appL _ step => exact .inr ⟨_, step, rfl⟩
  | appR _ step =>
    cases step with
    | base step => cases step
    | appL _ step => exact .inl ⟨_, step, rfl⟩
    | appR _ step => cases step with | base step => cases step

private theorem neutral_steps {name : Nat} {a b result : CSLibTerm}
    (steps : ReflTransGen FullBeta (neutral name a b) result) :
    ∃ a' b', ReflTransGen FullBeta a a' ∧ ReflTransGen FullBeta b b' ∧
      result = neutral name a' b' := by
  induction steps with
  | refl => exact ⟨a, b, .refl, .refl, rfl⟩
  | tail _ step ih =>
    obtain ⟨a', b', left, right, rfl⟩ := ih
    rcases neutral_step step with ⟨next, partStep, rfl⟩ | ⟨next, partStep, rfl⟩
    · exact ⟨next, b', left.tail partStep, right, rfl⟩
    · exact ⟨a', next, left, right.tail partStep, rfl⟩

private theorem halts_of_steps {source : Term} {result : CSLibTerm}
    (closed : Closed source) (steps : ReflTransGen FullBeta (toCSLib source) result)
    (normal : result.BetaNormal) : Halts source := by
  have noFree : result.fv = ∅ := by
    clear normal
    induction steps with
    | refl => exact toCSLib_fv source
    | tail _ step ih => exact Finset.subset_empty.mp ((FullBeta.step_not_fv step).trans_eq ih)
  obtain ⟨target, rfl⟩ := (exists_toCSLib_iff result).mpr noFree
  exact halts_iff_exists_betaNormal.mpr ⟨closed, target, betaSteps_iff.mpr steps, normal⟩

private theorem pairValue_steps {a b a' b' : Term} (ha : Closed a) (hb : Closed b)
    (left : BetaSteps a a') (right : BetaSteps b b') :
    BetaSteps (pairValue a b) (pairValue a' b') := by
  have ha' := lc (betaSteps_closed left ha)
  have hb' := lc (betaSteps_closed right hb)
  apply betaSteps_iff.mpr
  apply FullBeta.redex_abs_cong ∅
  intro name _
  have leftSteps := FullBeta.redex_app_l_cong
    (FullBeta.redex_app_r_cong (betaSteps_iff.mp left) (.fvar name)) (lc hb)
  have rightSteps := FullBeta.redex_app_r_cong (betaSteps_iff.mp right) (LC.app (.fvar name) ha')
  simpa [pairValue, toCSLib, open', openRec_app, openRec_bvar,
    open_lc 0 _ _ (lc ha), open_lc 0 _ _ (lc hb), open_lc 0 _ _ ha', open_lc 0 _ _ hb']
    using leftSteps.trans rightSteps

public theorem pairValue_halts_iff {a b : Term} (ha : Closed a) (hb : Closed b) :
    Halts (pairValue a b) ↔ Halts a ∧ Halts b := by
  constructor
  · intro halts
    obtain ⟨_, result, steps, normal⟩ := halts_iff_exists_betaNormal.mp halts
    obtain ⟨body, underAbs, shape⟩ := FullBeta.invert_steps_abs (betaSteps_iff.mp steps)
    have opened := FullBeta.steps_open_cong_l_abs _ _ (.fvar 0) underAbs (.fvar 0)
    have steps : ReflTransGen FullBeta (neutral 0 (toCSLib a) (toCSLib b)) (body.open' (.fvar 0)) :=
      by simpa [pairValue, toCSLib, neutral, open', openRec_app, openRec_bvar,
        open_lc 0 _ _ (lc ha), open_lc 0 _ _ (lc hb)] using opened
    obtain ⟨a', b', left, right, splitResult⟩ := neutral_steps steps
    change (toCSLib result).countRedexes = 0 at normal
    rw [shape] at normal
    change body.countRedexes = 0 at normal
    rw [← countRedexes_open_fvar body 0, splitResult] at normal
    change 0 + a'.countRedexes + b'.countRedexes = 0 at normal
    exact ⟨halts_of_steps ha left (show a'.countRedexes = 0 by omega),
      halts_of_steps hb right (show b'.countRedexes = 0 by omega)⟩
  · rintro ⟨left, right⟩
    obtain ⟨_, a', aSteps, aNormal⟩ := halts_iff_exists_betaNormal.mp left
    obtain ⟨_, b', bSteps, bNormal⟩ := halts_iff_exists_betaNormal.mp right
    exact halts_iff_exists_betaNormal.mpr
      ⟨pairValue_closed ha hb, pairValue a' b', pairValue_steps ha hb aSteps bSteps,
        (pairValue_normal_iff a' b').mpr ⟨aNormal, bNormal⟩⟩

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Encodings.Proofs
