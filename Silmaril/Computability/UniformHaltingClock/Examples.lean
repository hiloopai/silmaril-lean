module

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Silmaril.Computability.UniformHaltingClock.Thms

namespace Silmaril.Computability.UniformHaltingClock

open Turing.TM2.Stmt

private abbrev ScanState := Bool × Bool

private def scanBit (state : ScanState) (symbol : Option Bool) : ScanState :=
  (symbol.isSome, if symbol.isSome then !state.2 else state.2)

private def parity : Nat → Bool → Bool
  | 0, even => even
  | n + 1, even => parity n (!even)

private abbrev parityDecider : Program where
  tm := {
    K := Unit
    k₀ := ()
    k₁ := ()
    Γ := fun _ => Bool
    Λ := Unit
    main := ()
    σ := ScanState
    initialState := (false, true)
    m := fun _ => pop () scanBit (branch Prod.fst (goto fun _ => ()) halt) }
  finiteAlphabet _ := inferInstance
  inputSymbol := Equiv.refl Bool
  answer := Prod.snd

private def sourceCfg (label : Option Unit) (state : ScanState) (word : List Bool) :
    parityDecider.tm.Cfg := ⟨label, state, fun _ => word⟩

private theorem sourceScan (word : List Bool) (state : ScanState) :
    parityDecider.Path (word.length + 1) (sourceCfg (some ()) state word)
      (sourceCfg none (false, parity word.length state.2) []) := by
  induction word generalizing state with
  | nil => exact .cons rfl (.nil _)
  | cons b word ih =>
    refine .cons (next := sourceCfg (some ()) (true, !state.2) word) ?_ (ih _)
    rfl

private theorem sourceReturns (encoding : InputEncoding) (n : Nat) :
    parityDecider.Returns encoding n (parity (encoding.size n) true) (encoding.size n + 1) := by
  have initial : (parityDecider.machine encoding).initial n =
      sourceCfg (some ()) (false, true) (encoding.word n) := by
    simp [Program.machine, Turing.initList, sourceCfg, parityDecider]
    congr 1
  refine ⟨sourceCfg none (false, parity (encoding.size n) true) [], ?_, rfl, rfl⟩
  rw [initial]
  exact sourceScan _ _

private def linear : PolynomialClock := ⟨1, Nat.one_pos, 1⟩

private theorem parityDecides (encoding : InputEncoding) :
    HasTimeDecider .polynomial encoding (fun n => parity (encoding.size n) true = true) :=
  ⟨parityDecider, linear, fun n =>
    ⟨_, _, sourceReturns encoding n, by simp [ClockKind.budget, PolynomialClock.budget, linear], Iff.rfl⟩⟩

/-- Count the input into a unary deadline, with one extra tick for the final halt.
This scanner's behavior only depends on the length, so the tally also suffices to
replay its scan. Pop one tick per transition and read the result at the last tick. -/
private abbrev clockedParity : Program where
  tm := {
    K := Bool
    k₀ := false
    k₁ := false
    Γ := fun _ => Bool
    Λ := Bool
    main := false
    σ := ScanState
    initialState := (false, true)
    m := fun
      | false => pop false (fun state b => (b.isSome, state.2))
          (push true (fun _ => true) (branch Prod.fst (goto fun _ => false) (goto fun _ => true)))
      | true => pop true (fun state _ => state)
          (peek true scanBit (branch Prod.fst (goto fun _ => true) halt)) }
  finiteAlphabet _ := inferInstance
  inputSymbol := Equiv.refl Bool
  answer := Prod.snd

private def clockedCfg (label : Option Bool) (state : ScanState) (word tally : List Bool) :
    clockedParity.tm.Cfg := ⟨label, state, fun | false => word | true => tally⟩

private theorem setup (word tally : List Bool) (state : ScanState) :
    ∃ fuel : List Bool, fuel.length = tally.length + (word.length + 1) ∧
      clockedParity.Path (word.length + 1) (clockedCfg (some false) state word tally)
        (clockedCfg (some true) (false, state.2) [] fuel) := by
  induction word generalizing tally state with
  | nil =>
    refine ⟨true :: tally, rfl, .cons ?_ (.nil _)⟩
    simp [clockedParity, clockedCfg, Turing.TM2.step, Turing.TM2.stepAux]
    congr 2
    funext k
    cases k <;> rfl
  | cons bit word ih =>
    obtain ⟨fuel, length, rest⟩ := ih (true :: tally) (true, state.2)
    refine ⟨fuel, ?_, .cons ?_ rest⟩
    · simp only [List.length_cons] at length ⊢
      omega
    · simp [clockedParity, clockedCfg, Turing.TM2.step, Turing.TM2.stepAux]
      congr 2
      funext k
      cases k <;> rfl

private theorem scan (tally : List Bool) (tick : Bool) (state : ScanState) :
    clockedParity.Path (tally.length + 1) (clockedCfg (some true) state [] (tick :: tally))
      (clockedCfg none (false, parity tally.length state.2) [] []) := by
  induction tally generalizing tick state with
  | nil =>
    refine .cons ?_ (.nil _)
    simp [clockedParity, clockedCfg, Turing.TM2.step, Turing.TM2.stepAux, scanBit, parity]
    congr 2
    funext k
    cases k <;> rfl
  | cons b tally ih =>
    refine .cons (next := clockedCfg (some true) (true, !state.2) [] (b :: tally)) ?_ (ih _ _)
    simp [clockedParity, clockedCfg, Turing.TM2.step, Turing.TM2.stepAux, scanBit]
    congr 2
    funext k
    cases k <;> rfl

private theorem simulatorAnswer (encoding : InputEncoding) (n : Nat) :
    (parityDecider.acceptOnly.machine encoding).simulator.run n (encoding.size n + 1) =
      parity (encoding.size n) true := by
  let acceptor := parityDecider.acceptOnly.machine encoding
  have returns := sourceReturns encoding n
  cases eq : parity (encoding.size n) true with
  | true =>
    rw [eq] at returns
    exact (acceptor.simulator.run_eq_true_iff ..).mpr
      ⟨_, (parityDecider.firstHalt_acceptOnly encoding n _).mpr returns, Nat.le_refl _⟩
  | false =>
    rw [eq] at returns
    apply Bool.eq_false_iff.mpr
    intro simulated
    obtain ⟨time, halts, _⟩ := (acceptor.simulator.run_eq_true_iff ..).mp simulated
    have accepts := (parityDecider.firstHalt_acceptOnly encoding n time).mp halts
    exact Bool.noConfusion (Program.Returns.result_unique returns accepts)

private def paritySimulation (encoding : InputEncoding) :
    ClockedSimulation parityDecider.acceptOnly encoding .polynomial linear where
  decider := clockedParity
  fuelStack := true
  simulationEntry := true
  overhead := ⟨1, Nat.one_pos, 1⟩
  runs n := by
    have initial : (clockedParity.machine encoding).initial n =
        clockedCfg (some false) (false, true) (encoding.word n) [] := by
      simp [Program.machine, Turing.initList, clockedCfg, clockedParity]
      congr 1
      funext k
      cases k <;> rfl
    have deadline : ClockKind.polynomial.budget linear (encoding.size n) = encoding.size n + 1 := by
      simp [ClockKind.budget, PolynomialClock.budget, linear]
    obtain ⟨fuel, size, count⟩ := setup (encoding.word n) [] (false, true)
    simp only [List.length_nil, Nat.zero_add] at size
    change fuel.length = encoding.size n + 1 at size
    cases fuel with
    | nil => simp at size
    | cons tick tally =>
      have tallySize : tally.length = encoding.size n := Nat.succ.inj size
      refine ⟨_, _, clockedCfg (some true) (false, true) [] (tick :: tally),
        clockedCfg none (false, parity tally.length true) [] [], initial ▸ count,
        rfl, size.trans deadline.symm, scan tally tick _, rfl, ?_, ?_⟩
      · rw [deadline, simulatorAnswer, ← tallySize]
        rfl
      · rw [deadline]
        simp only [PolynomialClock.budget, Nat.pow_one, Nat.one_mul, tallySize]
        change encoding.size n + 1 + (encoding.size n + 1) ≤ _
        omega

example (encoding : InputEncoding) :
    HasClockedRecognizer .polynomial encoding (fun n => parity (encoding.size n) true = true) :=
  hasClockedRecognizer_of_hasTimeDecider (parityDecides encoding)

example (encoding : InputEncoding) :
    HasTimeDecider .polynomial encoding (fun n => parity (encoding.size n) true = true) := by
  refine hasTimeDecider_of_clockedSimulation (paritySimulation encoding) (fun n => ⟨?_, ?_⟩) ?_
  · rintro ⟨steps, first⟩
    exact Program.Returns.result_unique (sourceReturns encoding n)
      ((parityDecider.firstHalt_acceptOnly encoding n steps).mp first)
  · intro member
    exact ⟨_, (parityDecider.firstHalt_acceptOnly encoding n _).mpr (member ▸ sourceReturns encoding n)⟩
  · intro n member
    exact ⟨_, (parityDecider.firstHalt_acceptOnly encoding n _).mpr (member ▸ sourceReturns encoding n),
      by simp [ClockKind.budget, PolynomialClock.budget, inputFamily, linear]⟩

example (encoding : InputEncoding) :
    (parityDecider.acceptOnly.machine encoding).simulator.run 2 2 = false ∧
    (parityDecider.acceptOnly.machine encoding).simulator.run 2 3 = true ∧
    (parityDecider.acceptOnly.machine encoding).simulator.run 1 4 = false := by
  cases encoding <;> exact ⟨rfl, rfl, rfl⟩

end Silmaril.Computability.UniformHaltingClock
