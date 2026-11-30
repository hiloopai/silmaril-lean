module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Unary.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms

public section

open Cslib (SKI)
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Relation (ReflTransGen)

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Proofs

theorem churchNumeral_closed (n : Nat) : Closed (churchNumeral n) := by
  change WellScoped 2 (churchBody n)
  induction n with
  | zero => exact Nat.zero_lt_succ 1
  | succ n ih => exact ⟨Nat.lt_succ_self 1, ih⟩

theorem churchNumeral_betaNormal (n : Nat) : BetaNormal (churchNumeral n) := by
  change (toCSLib (churchBody n)).countRedexes = 0
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [churchBody, toCSLib, countRedexes, Nat.zero_add] using ih

private def standardSucc : Term :=
  .lam (.lam (.lam (.app (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0)))))

private theorem runFor_betaSteps {n : Nat} {a b : Term} (h : runFor n a = some b) :
    BetaSteps a b := by
  induction n generalizing a with
  | zero =>
    have e : a = b := Option.some.inj h
    cases e
    exact .refl
  | succ n ih =>
    obtain ⟨mid, hm, hb⟩ := Option.bind_eq_some_iff.mp h
    exact .head (leftmostStep_betaStep hm) (ih hb)

-- Check the finite reduction of the closed SKI successor in the kernel.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem successor_steps : BetaSteps successor standardSucc :=
  runFor_betaSteps (show runFor 133 successor = some standardSucc by decide)

private def iterateApp (f x : Lambda) : Nat → Lambda
  | 0 => x
  | n + 1 => .app f (iterateApp f x n)

private theorem churchBody_open (n : Nat) (f x : Lambda) (hf : f.LC) :
    (openRec 1 f (toCSLib (churchBody n))).open' x = iterateApp f x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (openRec 1 f (app (bvar 1) (toCSLib (churchBody n)))).open' x = _
    simpa only [open', openRec_app, openRec_bvar, ite_true, open_lc 0 x f hf,
      iterateApp] using congrArg (app f) ih

private theorem church_apply (n : Nat) {f x : Lambda} (hf : f.LC) (hx : x.LC) :
    ReflTransGen FullBeta (.app (.app (toCSLib (churchNumeral n)) f) x) (iterateApp f x n) := by
  let body := toCSLib (churchBody n)
  have hNum : (toCSLib (churchNumeral n)).LC := (closed_iff_lc _).mp (churchNumeral_closed n)
  have hs₁ : CBN (.app (.app (toCSLib (churchNumeral n)) f) x)
      (.app (.abs (openRec 1 f body)) x) :=
    .app hx (.base (.beta hNum hf))
  have hOpen : LC (.abs (openRec 1 f body)) := beta_lc hNum hf
  have hs₂ : CBN (.app (.abs (openRec 1 f body)) x) (iterateApp f x n) := by
    rw [← churchBody_open n f x hf]
    exact .base (.beta hOpen hx)
  exact CBN.to_redex (.head hs₁ (.single hs₂))

private theorem standardSucc_steps (n : Nat) :
    BetaSteps (.app standardSucc (churchNumeral n)) (churchNumeral (n + 1)) := by
  apply betaSteps_iff.mpr
  let num := toCSLib (churchNumeral n)
  let redexBody : Lambda :=
    .abs (.abs (.app (.bvar 1) (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))))
  let resultBody : Lambda :=
    .abs (.app (.bvar 1) (.app (.app num (.bvar 1)) (.bvar 0)))
  have hNum : num.LC := (closed_iff_lc _).mp (churchNumeral_closed n)
  have hSucc : redexBody.abs.LC := (closed_iff_lc standardSucc).mp (by decide)
  have hStep : FullBeta (redexBody.abs.app num) (abs resultBody) :=
    .base (.beta hSucc hNum)
  refine .head hStep ?_
  change ReflTransGen FullBeta resultBody.abs (abs (abs (toCSLib (churchBody (n + 1)))))
  apply FullBeta.redex_abs_cong ∅
  intro f _
  change ReflTransGen FullBeta (abs _) (abs _)
  apply FullBeta.redex_abs_cong ∅
  intro x _
  have h := FullBeta.redex_app_r_cong
    (church_apply n (.fvar f) (.fvar x)) (.fvar f)
  change ReflTransGen FullBeta
    ((openRec 1 (.fvar f) (app (bvar 1) (.app (.app num (.bvar 1)) (.bvar 0)))).open' (.fvar x))
    ((openRec 1 (.fvar f) (toCSLib (churchBody (n + 1)))).open' (.fvar x))
  rw [churchBody_open _ _ _ (.fvar f)]
  simpa only [open', openRec_app, openRec_bvar, openRec_fvar, ite_true, ite_eq_right Nat.one_ne_zero,
    open_lc 1 _ _ hNum, open_lc 0 _ _ hNum, iterateApp] using h

theorem churchNumeral_steps (n : Nat) :
    BetaSteps (ofSKI (SKI.toChurch n)) (churchNumeral n) := by
  induction n with
  | zero =>
    apply betaSteps_iff.mpr
    exact .single (.base (.beta ((closed_iff_lc (ofSKI .K)).mp (by decide))
      ((closed_iff_lc (ofSKI .I)).mp (by decide))))
  | succ n ih =>
    have hChurch := (closed_iff_lc _).mp (churchNumeral_closed n)
    have hSucc : (toCSLib successor).LC := (closed_iff_lc _).mp (by decide)
    have stepApp := (betaSteps_iff.mpr
      (FullBeta.redex_app_r_cong (betaSteps_iff.mp ih) hSucc) :
        BetaSteps (.app successor (ofSKI (SKI.toChurch n))) (.app successor (churchNumeral n)))
    have stepFn := (betaSteps_iff.mpr
      (FullBeta.redex_app_l_cong (betaSteps_iff.mp successor_steps) hChurch) :
        BetaSteps (.app successor (churchNumeral n)) (.app standardSucc (churchNumeral n)))
    exact stepApp.trans (stepFn.trans (standardSucc_steps n))

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Proofs
