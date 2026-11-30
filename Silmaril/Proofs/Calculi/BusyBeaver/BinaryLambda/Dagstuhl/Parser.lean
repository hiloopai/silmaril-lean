module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Dagstuhl.Defs
import Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples.Thms
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples.Defs
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Defs

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Dagstuhl.Proofs

open PaperExamples
open Relation (ReflTransGen)
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
  (FullBeta open_lc openRec openRec_app openRec_abs openRec_bvar open')

local notation:max "v[" n "]" => Term.var n
local infixl:70 " ⬝ " => Term.app
local prefix:65 "ƛ " => Term.lam

public theorem identity_nil :
    HaltsIn (interpret pair identityBits nil) 34 (tupleBody (.lam identity) nil) :=
  by decide +kernel

public theorem identity_residual :
    HaltsIn (interpret pair identityBits (streamPrefix [true, false] nil)) 34
      (tupleBody (.lam identity) (streamPrefix [true, false] nil)) := by decide +kernel

public theorem identity_opaque :
    runFor 34 (interpret pair identityBits omega) = some (tupleBody (.lam identity) omega) :=
  by decide +kernel

public theorem successor_index :
    HaltsIn (interpret pair (encode (.var 1)) nil) 32
      (tupleBody (ƛ (v[0] ⬝ falseTerm) ⬝ trueTerm) nil) := by decide +kernel

public theorem application_example :
    HaltsIn (interpret pair (encode (.app identity identity)) nil) 83
      (tupleBody (.lam identity) nil) := by decide +kernel

private theorem runSteps {source target : Term} {n : Nat}
    (h : runFor n source = some target) : BetaSteps source target := by
  induction n generalizing source with
  | zero =>
    simp [runFor] at h
    subst target
    rfl
  | succ n ih =>
    cases hs : leftmostStep source with
    | none => simp [runFor, hs] at h
    | some next =>
      simp [runFor, hs] at h
      exact (ih h).head (leftmostStep_betaStep hs)

-- The recursive calls contain the first reduct of E, with the right arm applied to itself.
private def worker : Term := (leftmostStep dagstuhlInterpreter).getD dagstuhlInterpreter

private theorem worker_step : leftmostStep dagstuhlInterpreter = some worker := by decide +kernel

private theorem worker_closed : Closed worker := leftmostStep_closed worker_step
private theorem true_closed : Closed trueTerm := true_code.2.2
private theorem false_closed : Closed falseTerm := false_code.2.2

private theorem scope_of_closed {term : Term} (h : Closed term) (depth : Nat) :
    WellScoped depth term :=
  (wellScoped_iff_lcAt depth term).mpr
    ((toCSLib term).lcAt_le 0 depth (Nat.zero_le _) ((wellScoped_iff_lcAt 0 term).mp h))

private theorem bit_closed (bit : Bool) : Closed (streamBit bit) := by
  cases bit with
  | false => exact true_closed
  | true => exact false_closed

public theorem streamPrefix_closed (bits : List Bool) {tail : Term} (h : Closed tail) :
    Closed (streamPrefix bits tail) := by
  induction bits with
  | nil => exact h
  | cons bit bits ih =>
    exact ⟨⟨by decide, scope_of_closed (bit_closed bit) 1⟩, scope_of_closed ih 1⟩

private theorem index_closed (index : Nat) : Closed (indexClosure index) := by
  induction index with
  | zero => exact ⟨by decide, scope_of_closed true_closed 1⟩
  | succ index ih => exact ⟨scope_of_closed ih 1, by decide, scope_of_closed false_closed 1⟩

private theorem closure_closed (term : Term) : Closed (parserClosure term) := by
  induction term with
  | var index => exact index_closed index
  | lam body ih => exact ⟨scope_of_closed ih 2, ⟨by decide, by decide⟩, by decide⟩
  | app f a ihF ihA => exact ⟨⟨scope_of_closed ihF 1, by decide⟩, scope_of_closed ihA 1, by decide⟩

private theorem open_closed {term : Term} (h : Closed term) (k : Nat) (replacement : CSLibTerm) :
    openRec k replacement (toCSLib term) = toCSLib term :=
  open_lc k replacement _ ((closed_iff_lc term).mp h)

attribute [local simp] toCSLib open' openRec_app openRec_abs openRec_bvar open_closed
  worker_closed true_closed false_closed bit_closed streamPrefix_closed index_closed closure_closed

-- Fill two holes by opening the continuation binder, then the residual-stream binder.
private def fillTwo (body continuation tail : Term) : CSLibTerm :=
  open' (openRec 1 (toCSLib continuation) (toCSLib body)) (toCSLib tail)

private theorem specializeRun {body result continuation tail : Term} {n : Nat}
    (h : runFor n (ƛ ƛ body) = some (ƛ ƛ result)) (hc : Closed continuation) (ht : Closed tail) :
    ReflTransGen FullBeta (fillTwo body continuation tail) (fillTwo result continuation tail) := by
  have hSteps := betaSteps_iff.mp (runSteps h)
  have hOuter := FullBeta.steps_open_cong_l_abs _ _ _ hSteps ((closed_iff_lc _).mp hc)
  exact FullBeta.steps_open_cong_l_abs _ _ _ hOuter ((closed_iff_lc _).mp ht)

private def readTwo (a b : Bool) : Term :=
  worker ⬝ v[1] ⬝ (tupleBody (streamBit a) (tupleBody (streamBit b) v[2]))

private def afterIndexSucc (continuation : Term) : Term :=
  ƛ continuation ⬝ (ƛ v[1] ⬝ (v[0] ⬝ falseTerm))

private def afterLambda (continuation : Term) : Term :=
  ƛ continuation ⬝ (ƛ ƛ v[2] ⬝ (tupleBody v[1] v[2]))

private def afterAppArg (continuation fn : Term) : Term :=
  ƛ continuation ⬝ (ƛ (fn ⬝ v[0]) ⬝ (v[1] ⬝ v[0]))

private def afterAppFn (continuation : Term) : Term :=
  ƛ worker ⬝ afterAppArg continuation v[2]

private theorem fill_readTwo (a b : Bool) {c t : Term} (hc : Closed c) :
    fillTwo (readTwo a b) c t = toCSLib (worker ⬝ c ⬝ streamPrefix [a, b] t) := by
  simp [fillTwo, readTwo, tupleBody, streamPrefix, hc]

private theorem transition_zero {c t : Term} (hc : Closed c) (ht : Closed t) :
    BetaSteps (worker ⬝ c ⬝ streamPrefix [true, false] t) (c ⬝ indexClosure 0 ⬝ t) := by
  have h : runFor 13 (ƛ ƛ readTwo true false) = some (ƛ ƛ v[1] ⬝ indexClosure 0 ⬝ v[0]) :=
    by decide +kernel
  apply betaSteps_iff.mpr
  have steps := specializeRun h hc ht
  rw [fill_readTwo _ _ hc] at steps
  simpa [fillTwo, hc] using steps

-- `c` is the continuation index outside the binder for the first decoded term.
private def afterFirst (bit : Term) (c : Nat) : Term :=
  ƛ bit ⬝ (v[c + 1] ⬝ (ƛ ƛ v[2] ⬝ tupleBody v[1] v[2])) ⬝
    (worker ⬝ afterAppArg v[c + 2] v[2])

private theorem app_left {source target arg : Term} (h : BetaSteps source target)
    (ha : Closed arg) : BetaSteps (source ⬝ arg) (target ⬝ arg) :=
  betaSteps_iff.mpr (FullBeta.redex_app_l_cong (betaSteps_iff.mp h) ((closed_iff_lc _).mp ha))

private theorem transition_succ {c t : Term} (hc : Closed c) (ht : Closed t) :
    BetaSteps (worker ⬝ c ⬝ streamPrefix [true, true] t)
      (worker ⬝ afterIndexSucc c ⬝ streamPrefix [true] t) := by
  have h : runFor 14 (ƛ ƛ readTwo true true) =
      some (ƛ ƛ worker ⬝ afterIndexSucc v[2] ⬝ tupleBody falseTerm v[1]) := by decide +kernel
  apply betaSteps_iff.mpr
  have steps := specializeRun h hc ht
  rw [fill_readTwo _ _ hc] at steps
  simpa [fillTwo, afterIndexSucc, tupleBody, streamPrefix, streamBit, hc] using steps

-- Leftmost evaluation first reaches the recursive call. Full β-congruence
-- then selects the branch in its continuation before that call runs.
private theorem transition_first (bit : Bool) {c t result : Term}
    (hc : Closed c) (ht : Closed t)
    (select : runFor 2 (ƛ ƛ afterFirst (streamBit bit) 1) = some (ƛ ƛ result)) :
    ReflTransGen FullBeta (toCSLib (worker ⬝ c ⬝ streamPrefix [false, bit] t))
      (((toCSLib worker).app (fillTwo result c t)).app (toCSLib t)) := by
  have branch : runFor 11 (ƛ ƛ readTwo false bit) =
      some (ƛ ƛ worker ⬝ afterFirst (streamBit bit) 1 ⬝ v[0]) := by
    cases bit <;> decide +kernel
  have h := specializeRun branch hc ht
  rw [fill_readTwo _ _ hc] at h
  have chosen := specializeRun select hc ht
  have underApp := FullBeta.redex_app_l_cong (FullBeta.redex_app_r_cong chosen
    ((closed_iff_lc _).mp worker_closed)) ((closed_iff_lc _).mp ht)
  exact (by simpa [fillTwo, hc] using h : ReflTransGen FullBeta _
    (((toCSLib worker).app (fillTwo (afterFirst (streamBit bit) 1) c t)).app (toCSLib t))).trans underApp

private theorem transition_lam {c t : Term} (hc : Closed c) (ht : Closed t) :
    BetaSteps (worker ⬝ c ⬝ streamPrefix [false, false] t)
      (worker ⬝ afterLambda c ⬝ t) := by
  apply betaSteps_iff.mpr
  simpa [fillTwo, afterLambda, tupleBody, hc] using
    transition_first false hc ht (result := afterLambda v[2]) (by decide +kernel)

private theorem transition_app {c t : Term} (hc : Closed c) (ht : Closed t) :
    BetaSteps (worker ⬝ c ⬝ streamPrefix [false, true] t)
      (worker ⬝ afterAppFn c ⬝ t) := by
  apply betaSteps_iff.mpr
  simpa [fillTwo, afterAppFn, afterAppArg, hc] using
    transition_first true hc ht (result := afterAppFn v[3]) (by decide +kernel)

private theorem contract {body arg result : Term} (hb : Closed (ƛ body)) (ha : Closed arg)
    (h : open' (toCSLib body) (toCSLib arg) = toCSLib result) :
    BetaSteps ((ƛ body) ⬝ arg) result := by
  apply ReflTransGen.single
  change FullBeta ((toCSLib body).abs.app (toCSLib arg)) (toCSLib result)
  rw [← h]
  exact .base (.beta ((closed_iff_lc _).mp hb) ((closed_iff_lc _).mp ha))

private theorem succ_cont_closed {c : Term} (hc : Closed c) : Closed (afterIndexSucc c) :=
  ⟨scope_of_closed hc 1, ⟨by decide, by decide, scope_of_closed false_closed 2⟩⟩

private theorem lam_cont_closed {c : Term} (hc : Closed c) : Closed (afterLambda c) :=
  ⟨scope_of_closed hc 1, ⟨by decide, ⟨by decide, by decide⟩, by decide⟩⟩

private theorem arg_cont_closed {c f : Term} (hc : WellScoped 1 c) (hf : WellScoped 2 f) :
    Closed (afterAppArg c f) := ⟨hc, ⟨hf, by decide⟩, by decide, by decide⟩

private theorem fn_cont_closed {c : Term} (hc : Closed c) : Closed (afterAppFn c) :=
  ⟨scope_of_closed worker_closed 1,
    scope_of_closed hc 2, ⟨by decide, by decide⟩, by decide, by decide⟩

private theorem apply_succ_cont {c : Term} (hc : Closed c) (n : Nat) :
    BetaSteps (afterIndexSucc c ⬝ indexClosure n) (c ⬝ indexClosure (n + 1)) := by
  apply contract (succ_cont_closed hc) (index_closed n)
  simp [indexClosure, hc]

private theorem apply_lam_cont {c : Term} (hc : Closed c) (body : Term) :
    BetaSteps (afterLambda c ⬝ parserClosure body) (c ⬝ parserClosure (ƛ body)) := by
  apply contract (lam_cont_closed hc) (closure_closed body)
  simp [parserClosure, tupleBody, hc]

private theorem apply_fn_cont {c : Term} (hc : Closed c) (fn : Term) :
    BetaSteps (afterAppFn c ⬝ parserClosure fn) (worker ⬝ afterAppArg c (parserClosure fn)) := by
  apply contract (fn_cont_closed hc) (closure_closed fn)
  simp [afterAppArg, hc]

private theorem apply_arg_cont {c : Term} (hc : Closed c) (fn arg : Term) :
    BetaSteps (afterAppArg c (parserClosure fn) ⬝ parserClosure arg)
      (c ⬝ parserClosure (fn ⬝ arg)) := by
  apply contract (arg_cont_closed (scope_of_closed hc 1) (scope_of_closed (closure_closed fn) 2))
    (closure_closed arg)
  simp [parserClosure, hc]

public theorem streamPrefix_append (bits more : List Bool) (tail : Term) :
    streamPrefix (bits ++ more) tail = streamPrefix bits (streamPrefix more tail) := by
  induction bits with
  | nil => rfl
  | cons bit bits ih => simp [streamPrefix, ih]

private theorem worker_index (n : Nat) {c t : Term} (hc : Closed c) (ht : Closed t) :
    BetaSteps (worker ⬝ c ⬝ streamPrefix (encode (.var n)) t) (c ⬝ indexClosure n ⬝ t) := by
  induction n generalizing c with
  | zero => exact transition_zero hc ht
  | succ n ih =>
    have bits : encode (.var (n + 1)) = true :: encode (.var n) := by
      simp [encode, List.replicate_succ]
    have first := transition_succ (c := c) (t := streamPrefix (List.replicate n true ++ [false]) t)
      hc (streamPrefix_closed _ ht)
    have steps : BetaSteps (worker ⬝ c ⬝ streamPrefix (encode (.var (n + 1))) t)
        (worker ⬝ afterIndexSucc c ⬝ streamPrefix (encode (.var n)) t) := by
      simpa only [bits, encode, List.replicate_succ, List.cons_append, streamPrefix] using first
    exact steps.trans ((ih (succ_cont_closed hc)).trans (app_left (apply_succ_cont hc n) ht))

private theorem worker_parse (term : Term) {c t : Term} (hc : Closed c) (ht : Closed t) :
    BetaSteps (worker ⬝ c ⬝ streamPrefix (encode term) t) (c ⬝ parserClosure term ⬝ t) := by
  induction term generalizing c t with
  | var n => exact worker_index n hc ht
  | lam body ih =>
    exact (transition_lam hc (streamPrefix_closed (encode body) ht)).trans
      ((ih (lam_cont_closed hc) ht).trans (app_left (apply_lam_cont hc body) ht))
  | app fn arg ihFn ihArg =>
    have argStream := streamPrefix_closed (encode arg) ht
    have first := transition_app hc (streamPrefix_closed (encode fn) argStream)
    have parseFn := ihFn (fn_cont_closed hc) argStream
    have passFn := app_left (apply_fn_cont hc fn) argStream
    have parseArg := ihArg
      (arg_cont_closed (scope_of_closed hc 1) (scope_of_closed (closure_closed fn) 2)) ht
    simpa only [encode, streamPrefix, streamPrefix_append] using
      first.trans (parseFn.trans (passFn.trans (parseArg.trans (app_left (apply_arg_cont hc fn arg) ht))))

public theorem encode_reduces (term : Term) {continuation tail : Term}
    (hc : Closed continuation) (ht : Closed tail) :
    BetaSteps (interpret continuation (encode term) tail)
      (continuation ⬝ parserClosure term ⬝ tail) :=
  (app_left (app_left (ReflTransGen.single (leftmostStep_betaStep worker_step)) hc)
    (streamPrefix_closed (encode term) ht)).trans (worker_parse term hc ht)

public theorem parserClosure_closed (term : Term) : Closed (parserClosure term) := closure_closed term

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Dagstuhl.Proofs
