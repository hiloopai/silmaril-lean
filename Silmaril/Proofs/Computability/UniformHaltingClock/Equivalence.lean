module

public import Silmaril.Computability.UniformHaltingClock.Defs
import Silmaril.Computability.MeasuredFamily.Thms

public section

namespace Silmaril.Proofs.Computability.UniformHaltingClock

open Silmaril.Computability
open Silmaril.Computability.UniformHaltingClock
open Silmaril.Semantics.Operational (StepsN)

private theorem stepsAppend {State : Type} {step : State → State → Prop}
    {a b c : State} {m n : Nat} (first : StepsN step m a b) (second : StepsN step n b c) :
    StepsN step (m + n) a c := by
  induction first with
  | nil => simpa using second
  | cons edge _ ih => simpa [Nat.succ_add] using StepsN.cons edge (ih second)

private theorem stepsEndUnique {State : Type} {step : State → Option State}
    {a b c : State} {n : Nat} (first : StepsN (fun x y => step x = some y) n a b)
    (second : StepsN (fun x y => step x = some y) n a c) : b = c := by
  induction first with
  | nil => cases second; rfl
  | cons edge _ ih =>
    cases second with
    | cons other tail =>
      cases Option.some.inj (edge.symm.trans other)
      exact ih tail

private theorem growClock (clock : PolynomialClock) (n : Nat) :
    n + 1 + clock.budget n ≤ (clock.coefficient + 1) * (n + 1) ^ (clock.degree + 1) := by
  have size : n + 1 ≤ (n + 1) ^ (clock.degree + 1) := by
    simpa only [Nat.pow_one] using
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_left 1 clock.degree)
  have power := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ clock.degree)
  calc
    _ ≤ (n + 1) ^ (clock.degree + 1) + clock.coefficient * (n + 1) ^ (clock.degree + 1) :=
      Nat.add_le_add size (Nat.mul_le_mul_left _ power)
    _ = _ := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem polynomialOverhead (clock overhead : PolynomialClock) :
    ∃ result : PolynomialClock, ∀ n, overhead.budget (n + clock.budget n) ≤ result.budget n := by
  refine ⟨⟨overhead.coefficient * (clock.coefficient + 1) ^ overhead.degree,
    Nat.mul_pos overhead.positive (Nat.pow_pos (Nat.succ_pos _)),
    (clock.degree + 1) * overhead.degree⟩, fun n => ?_⟩
  calc
    _ ≤ overhead.coefficient *
        ((clock.coefficient + 1) * (n + 1) ^ (clock.degree + 1)) ^ overhead.degree :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simpa [Nat.add_right_comm] using growClock clock n) _)
    _ = _ := by simp only [PolynomialClock.budget, Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]

private theorem exponentialOverhead (clock overhead : PolynomialClock) :
    ∃ result : PolynomialClock,
      ∀ n, overhead.budget (n + clock.exponentialBudget n) ≤ result.exponentialBudget n := by
  refine ⟨⟨overhead.coefficient + (clock.coefficient + 2) * overhead.degree,
    Nat.lt_of_lt_of_le overhead.positive (Nat.le_add_right ..), clock.degree + 1⟩, fun n => ?_⟩
  let power := (n + 1) ^ (clock.degree + 1)
  let exponent := (clock.coefficient + 1) * power
  have grow : n + 1 + clock.budget n ≤ exponent := growClock clock n
  have size : n + 1 ≤ 2 ^ exponent :=
    ((Nat.le_add_right ..).trans grow).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have fuel : clock.exponentialBudget n ≤ 2 ^ exponent :=
    Nat.pow_le_pow_right (by decide) ((Nat.le_add_left ..).trans grow)
  have total : n + clock.exponentialBudget n + 1 ≤ 2 ^ (exponent + 1) := by
    simpa only [Nat.add_right_comm n, Nat.pow_succ, Nat.mul_two] using Nat.add_le_add size fuel
  have powerPos : 1 ≤ power := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have raised : exponent + 1 ≤ (clock.coefficient + 2) * power := by
    change exponent + 1 ≤ (clock.coefficient + 1 + 1) * power
    rw [Nat.add_mul (clock.coefficient + 1) 1, Nat.one_mul]
    exact Nat.add_le_add_left powerPos exponent
  have exponentBound : overhead.coefficient + (exponent + 1) * overhead.degree ≤
      (overhead.coefficient + (clock.coefficient + 2) * overhead.degree) * power := calc
    _ ≤ overhead.coefficient * power + ((clock.coefficient + 2) * power) * overhead.degree :=
      Nat.add_le_add (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left overhead.coefficient powerPos)
        (Nat.mul_le_mul_right _ raised)
    _ = _ := by
      rw [Nat.add_mul overhead.coefficient ((clock.coefficient + 2) * overhead.degree)]
      congr 1
      ac_rfl
  calc
    _ ≤ 2 ^ overhead.coefficient * (2 ^ (exponent + 1)) ^ overhead.degree :=
      Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left total _)
    _ = 2 ^ (overhead.coefficient + (exponent + 1) * overhead.degree) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) exponentBound

theorem overheadBound (kind : ClockKind) (clock overhead : PolynomialClock) :
    ∃ result : PolynomialClock, ∀ n, overhead.budget (n + kind.budget clock n) ≤ kind.budget result n :=
  match kind with
  | .polynomial => polynomialOverhead clock overhead
  | .exponential => exponentialOverhead clock overhead

private def liftConfiguration (p : Program) (cfg : p.tm.Cfg) : p.acceptOnly.tm.Cfg :=
  ⟨match cfg.l with
    | some label => some (some label)
    | none => if p.answer cfg.var then none else some none,
   cfg.var, cfg.stk⟩

private theorem stepAuxLift (p : Program) (stmt : p.tm.Stmt) (v : p.tm.σ)
    (contents : ∀ k, List (p.tm.Γ k)) :
    Turing.TM2.stepAux (p.acceptOnlyStmt stmt) v contents =
      liftConfiguration p (Turing.TM2.stepAux stmt v contents) := by
  induction stmt generalizing v contents with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih =>
    simp only [Program.acceptOnlyStmt, Turing.TM2.stepAux, ih]
    rfl
  | branch f _ _ ih₁ ih₂ =>
    cases h : f v <;> simp [Program.acceptOnlyStmt, h, ih₁, ih₂] <;> rfl
  | goto => rfl
  | halt => cases h : p.answer v <;> simp [Program.acceptOnlyStmt, liftConfiguration, h] <;> rfl

private theorem stepLift (p : Program) (cfg : p.tm.Cfg) :
    p.acceptOnly.tm.step (liftConfiguration p cfg) =
      match p.tm.step cfg with
      | some next => some (liftConfiguration p next)
      | none => if p.answer cfg.var then none else some (liftConfiguration p cfg) := by
  rcases cfg with ⟨label, v, contents⟩
  cases label with
  | none => cases h : p.answer v <;> simp [liftConfiguration, Program.acceptOnly, h] <;> rfl
  | some l => exact congrArg some (stepAuxLift p (p.tm.m l) v contents)

private theorem zeroPath {State : Type} {step : State → State → Prop} {start : State}
    {terminal : State → Prop} :
    (∃ final, StepsN step 0 start final ∧ terminal final) ↔ terminal start :=
  ⟨fun ⟨_, path, last⟩ => by cases path; exact last, fun last => ⟨_, .nil _, last⟩⟩

private theorem succPath {State : Type} {step : State → Option State} {start : State}
    {terminal : State → Prop} {n : Nat} :
    (∃ final, StepsN (fun x y => step x = some y) (n + 1) start final ∧ terminal final) ↔
      ∃ next, step start = some next ∧
        ∃ final, StepsN (fun x y => step x = some y) n next final ∧ terminal final :=
  ⟨fun ⟨_, path, last⟩ => by cases path with | cons edge tail => exact ⟨_, edge, _, tail, last⟩,
    fun ⟨_, edge, _, tail, last⟩ => ⟨_, .cons edge tail, last⟩⟩

private theorem rejectedNoAccept (p : Program) (cfg : p.tm.Cfg) (steps : Nat)
    (terminal : p.tm.step cfg = none) (reject : p.answer cfg.var = false) :
    ¬ ∃ final, p.Path steps cfg final ∧ p.tm.step final = none ∧ p.answer final.var = true := by
  cases steps with
  | zero => simp [zeroPath, reject]
  | succ steps => simp [succPath, terminal, -Turing.FinTM2.step]

private theorem liftedHalt (p : Program) (cfg : p.tm.Cfg) (steps : Nat) :
    (∃ final, p.acceptOnly.Path steps (liftConfiguration p cfg) final ∧
      p.acceptOnly.tm.step final = none) ↔
    (∃ final, p.Path steps cfg final ∧ p.tm.step final = none ∧ p.answer final.var = true) := by
  induction steps generalizing cfg with
  | zero =>
    simp only [zeroPath, stepLift]
    cases p.tm.step cfg <;> cases p.answer cfg.var <;> simp
  | succ steps ih =>
    simp only [succPath, stepLift]
    cases h : p.tm.step cfg with
    | some next => simpa [Program.Path] using ih next
    | none =>
      cases b : p.answer cfg.var with
      | true => simp
      | false => simpa [Program.Path] using (ih cfg).not.mpr (rejectedNoAccept p cfg steps h b)

theorem firstHaltAcceptOnly (p : Program) (encoding : InputEncoding) (n steps : Nat) :
    (p.acceptOnly.machine encoding).haltCost.FirstHalt n steps ↔ p.Returns encoding n true steps :=
  liftedHalt p ((p.machine encoding).initial n) steps

theorem returnsUnique {p : Program} {encoding : InputEncoding} {n a b : Nat} {r s : Bool}
    (first : p.Returns encoding n r a) (second : p.Returns encoding n s b) : r = s := by
  obtain ⟨lastA, pathA, terminalA, resultA⟩ := first
  obtain ⟨lastB, pathB, terminalB, resultB⟩ := second
  have time := (p.machine encoding).haltCost.unique (p := n)
    ⟨lastA, pathA, terminalA⟩ ⟨lastB, pathB, terminalB⟩
  subst b
  cases stepsEndUnique pathA pathB
  exact resultA.symm.trans resultB

theorem hasClockedRecognizer_of_hasTimeDecider {kind encoding language}
    (decides : HasTimeDecider kind encoding language) : HasClockedRecognizer kind encoding language := by
  obtain ⟨p, clock, run⟩ := decides
  have onMember : ∀ n, language n → ∃ steps, p.Returns encoding n true steps ∧
      steps ≤ kind.budget clock (encoding.size n) := by
    intro n member
    obtain ⟨result, steps, returns, time, spec⟩ := run n
    exact ⟨steps, (spec.mpr member) ▸ returns, time⟩
  refine ⟨p.acceptOnly, clock, fun n => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨steps, halts⟩
    obtain ⟨result, _, returns, _, spec⟩ := run n
    exact spec.mp (returnsUnique returns ((firstHaltAcceptOnly p encoding n steps).mp halts))
  · intro member
    obtain ⟨steps, returns, _⟩ := onMember n member
    exact ⟨steps, (firstHaltAcceptOnly p encoding n steps).mpr returns⟩
  · intro n member
    obtain ⟨steps, returns, time⟩ := onMember n member
    exact ⟨steps, (firstHaltAcceptOnly p encoding n steps).mpr returns, time⟩

theorem clockedSimulation_returns {kind encoding source clock}
    (compiled : ClockedSimulation source encoding kind clock) :
    ∃ runtime : PolynomialClock, ∀ n, ∃ result steps,
      compiled.decider.Returns encoding n result steps ∧
      steps ≤ kind.budget runtime (encoding.size n) ∧
      (result = true ↔
        (source.machine encoding).haltCost.HaltsWithin n (kind.budget clock (encoding.size n))) := by
  obtain ⟨resultClock, runningTime⟩ := overheadBound kind clock compiled.overhead
  refine ⟨resultClock, fun n => ?_⟩
  obtain ⟨setup, simulation, ready, final, prep, _, _, finish, terminal, result, time⟩ := compiled.runs n
  exact ⟨_, setup + simulation, ⟨final, stepsAppend prep finish, terminal, rfl⟩,
    time.trans (runningTime (encoding.size n)),
    by rw [result, (source.machine encoding).simulator.run_eq_true_iff]⟩

theorem hasTimeDecider_of_clockedSimulation {kind encoding language source clock}
    (compiled : ClockedSimulation source encoding kind clock)
    (recognizes : (inputFamily encoding language).Recognizes (source.machine encoding).haltCost)
    (bound : (inputFamily encoding language).BoundedBy (source.machine encoding).haltCost (kind.budget clock)) :
    HasTimeDecider kind encoding language := by
  obtain ⟨resultClock, decides⟩ := clockedSimulation_returns compiled
  refine ⟨compiled.decider, resultClock, fun n => ?_⟩
  obtain ⟨result, steps, returns, time, correct⟩ := decides n
  exact ⟨result, steps, returns, time, correct.trans
    ⟨fun ⟨steps, halt, _⟩ => (recognizes n).mp ⟨steps, halt⟩, bound n⟩⟩

end Silmaril.Proofs.Computability.UniformHaltingClock
