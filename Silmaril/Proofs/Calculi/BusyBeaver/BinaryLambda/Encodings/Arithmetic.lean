module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Encodings.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Encodings.Reduction

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Encodings.Proofs

open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Relation (ReflTransGen)

local notation:max "b[" i "]" => (bvar i : CSLibTerm)
local infixl:70 " ⬝ " => Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app
local prefix:65 "ƛ " => Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.abs

private abbrev iter (n : Nat) (fn arg : CSLibTerm) : CSLibTerm := Nat.repeat fn.app n arg

private theorem toCSLib_repeat (n : Nat) (fn arg : Term) :
    toCSLib (Nat.repeat (Term.app fn) n arg) = iter n (toCSLib fn) (toCSLib arg) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg ((toCSLib fn).app) ih

public theorem church_closed_normal (n : Nat) : Closed (church n) ∧ BetaNormal (church n) := by
  have body : WellScoped 2 (Nat.repeat (Term.app (.var 1)) n (.var 0)) ∧
      (iter n b[1] b[0]).countRedexes = 0 := by
    induction n with
    | zero => decide
    | succ n ih =>
      refine ⟨⟨by decide, ih.1⟩, ?_⟩
      change 0 + (iter n b[1] b[0]).countRedexes = 0
      simpa only [Nat.zero_add] using ih.2
  refine ⟨body.1, ?_⟩
  change (toCSLib (Nat.repeat (Term.app (.var 1)) n (.var 0))).countRedexes = 0
  simpa only [toCSLib_repeat, toCSLib] using body.2

private theorem numeral (n : Nat) : toCSLib (church n) = (ƛ ƛ iter n b[1] b[0]) := by
  simp only [church, toCSLib, toCSLib_repeat]

private theorem open_iter (depth n : Nat) (sub fn arg : CSLibTerm) :
    openRec depth sub (iter n fn arg) = iter n (openRec depth sub fn) (openRec depth sub arg) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg ((openRec depth sub fn).app) ih

private theorem iter_add (m n : Nat) (fn arg : CSLibTerm) :
    iter m fn (iter n fn arg) = iter (m + n) fn arg := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    exact congrArg fn.app ih

private theorem numeral_lc (n : Nat) : (toCSLib (church n)).LC :=
  lc (church_closed_normal n).1

private theorem iter_lc (n : Nat) {fn arg : CSLibTerm} (hf : fn.LC) (ha : arg.LC) :
    (iter n fn arg).LC := by
  induction n with
  | zero => exact ha
  | succ n ih => exact .app hf ih

private theorem numeral_apply (n : Nat) {fn arg : CSLibTerm} (hf : fn.LC) (ha : arg.LC) :
    ReflTransGen FullBeta (toCSLib (church n) ⬝ fn ⬝ arg) (iter n fn arg) := by
  have num := numeral_lc n
  rw [numeral] at num ⊢
  have start := contract num hf (show _ = (ƛ iter n fn b[0]) by
    simp [open', openRec_abs, open_iter, openRec_bvar])
  refine (ReflTransGen.single (Xi.appR ha start)).tail ?_
  exact contract (FullBeta.step_lc_r start) ha (by
    simp [open', open_iter, open_lc 0 _ _ hf, openRec_bvar])

public theorem church_apply (n : Nat) {fn arg : Term} (hf : Closed fn) (ha : Closed arg) :
    BetaSteps (.app (.app (church n) fn) arg) (Nat.repeat (Term.app fn) n arg) := by
  apply betaSteps_iff.mpr
  simpa only [toCSLib, toCSLib_repeat] using numeral_apply n (lc hf) (lc ha)

public theorem churchSucc_apply (n : Nat) :
    BetaSteps (.app churchSucc (church n)) (church (n + 1)) := by
  apply betaSteps_iff.mpr
  have start := contract (lc (term := churchSucc) (by decide)) (numeral_lc n)
    (rfl : _ = (ƛ ƛ b[1] ⬝ (toCSLib (church n) ⬝ b[1] ⬝ b[0])))
  refine (ReflTransGen.single start).trans ?_
  rw [numeral (n + 1)]
  apply FullBeta.redex_abs_cong ∅
  intro fn _
  apply FullBeta.redex_abs_cong ∅
  intro arg _
  simpa [open', openRec_abs, openRec_app, openRec_bvar, openRec_fvar, open_iter,
    open_lc 1 _ _ (numeral_lc n), open_lc 0 _ _ (numeral_lc n), Nat.repeat] using
    FullBeta.redex_app_r_cong (numeral_apply n (.fvar fn) (.fvar arg)) (.fvar fn)

public theorem churchAdd_apply (m n : Nat) :
    BetaSteps (.app (.app churchAdd (church m)) (church n)) (church (m + n)) := by
  apply betaSteps_iff.mpr
  have start := contract (lc (term := churchAdd) (by decide)) (numeral_lc m)
    (rfl : _ = (ƛ ƛ ƛ toCSLib (church m) ⬝ b[1] ⬝ (b[2] ⬝ b[1] ⬝ b[0])))
  have next := contract (FullBeta.step_lc_r start) (numeral_lc n)
    (show _ = (ƛ ƛ toCSLib (church m) ⬝ b[1] ⬝ (toCSLib (church n) ⬝ b[1] ⬝ b[0])) by
      simp [open', openRec_abs, openRec_app, openRec_bvar, open_lc 2 _ _ (numeral_lc m)])
  refine ((ReflTransGen.single (Xi.appR (numeral_lc n) start)).tail next).trans ?_
  rw [numeral (m + n)]
  apply FullBeta.redex_abs_cong ∅
  intro fn _
  apply FullBeta.redex_abs_cong ∅
  intro arg _
  have hf : (fvar fn : CSLibTerm).LC := .fvar fn
  have ha : (fvar arg : CSLibTerm).LC := .fvar arg
  have steps := (FullBeta.redex_app_r_cong (numeral_apply n hf ha)
    (LC.app (numeral_lc m) hf)).trans (numeral_apply m hf (iter_lc n hf ha))
  rw [iter_add] at steps
  simpa [open', openRec_abs, openRec_app, openRec_bvar, openRec_fvar, open_iter,
    open_lc 1 _ _ (numeral_lc m), open_lc 0 _ _ (numeral_lc m),
    open_lc 1 _ _ (numeral_lc n), open_lc 0 _ _ (numeral_lc n)] using steps

private theorem iter_mul (m n : Nat) {fn arg : CSLibTerm} (hf : fn.LC) (ha : arg.LC) :
    ReflTransGen FullBeta (iter m (toCSLib (church n) ⬝ fn) arg) (iter (m * n) fn arg) := by
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    exact .refl
  | succ m ih =>
    have fnLC := LC.app (numeral_lc n) hf
    have steps := (FullBeta.redex_app_r_cong ih fnLC).trans
      (numeral_apply n hf (iter_lc (m * n) hf ha))
    rw [iter_add, Nat.add_comm, ← Nat.succ_mul] at steps
    exact steps

public theorem churchMul_apply (m n : Nat) :
    BetaSteps (.app (.app churchMul (church m)) (church n)) (church (m * n)) := by
  apply betaSteps_iff.mpr
  have start := contract (lc (term := churchMul) (by decide)) (numeral_lc m)
    (rfl : _ = (ƛ ƛ ƛ toCSLib (church m) ⬝ (b[2] ⬝ b[1]) ⬝ b[0]))
  have next := contract (FullBeta.step_lc_r start) (numeral_lc n)
    (show _ = (ƛ ƛ toCSLib (church m) ⬝ (toCSLib (church n) ⬝ b[1]) ⬝ b[0]) by
      simp [open', openRec_abs, openRec_app, openRec_bvar, open_lc 2 _ _ (numeral_lc m)])
  refine ((ReflTransGen.single (Xi.appR (numeral_lc n) start)).tail next).trans ?_
  rw [numeral (m * n)]
  apply FullBeta.redex_abs_cong ∅
  intro fn _
  apply FullBeta.redex_abs_cong ∅
  intro arg _
  have hf : (fvar fn : CSLibTerm).LC := .fvar fn
  have ha : (fvar arg : CSLibTerm).LC := .fvar arg
  have steps := (numeral_apply m (LC.app (numeral_lc n) hf) ha).trans (iter_mul m n hf ha)
  simpa [open', openRec_abs, openRec_app, openRec_bvar, openRec_fvar, open_iter,
    open_lc 1 _ _ (numeral_lc m), open_lc 0 _ _ (numeral_lc m),
    open_lc 1 _ _ (numeral_lc n), open_lc 0 _ _ (numeral_lc n)] using steps

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Encodings.Proofs
