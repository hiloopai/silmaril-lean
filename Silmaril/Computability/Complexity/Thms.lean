module

public import Silmaril.Computability.Complexity.Defs
public import Silmaril.Computability.CappedSpace.Thms
public import Silmaril.Computability.UniformHaltingClock.Thms
import Silmaril.Proofs.Computability.Complexity.Certificate

@[expose] public section

namespace Silmaril.Computability.Complexity

open Silmaril.Computability
open Silmaril.Computability.UniformHaltingClock
open Silmaril.Computability.CappedSpace

theorem p_subset_exptime {encoding : InputEncoding} {language : Language}
    (p : P encoding language) : EXPTIME encoding language := by
  obtain ⟨program, clock, correct⟩ := p
  refine ⟨program, clock, fun n => ?_⟩
  obtain ⟨result, steps, returns, bound, specification⟩ := correct n
  refine ⟨result, steps, returns, bound.trans ?_, specification⟩
  exact Nat.le_of_lt Nat.lt_two_pow_self

theorem coNP_def (encoding : InputEncoding) (language : Language) :
    coNP encoding language ↔ NP encoding (fun n => ¬ language n) := Iff.rfl

/-- Compile a total checker for acceptance by the inclusive deadline, charging
both clock construction and simulation in TM2 transitions. -/
theorem hasPolynomialDecider_acceptsWithin {encoding : InputEncoding}
    (verifier : Program) (deadline : PolynomialClock) :
    HasTimeDecider .polynomial encoding (fun m =>
      ∃ steps, verifier.Returns encoding m true steps ∧ steps ≤ deadline.budget (encoding.size m)) :=
  Proofs.Computability.Complexity.boundedVerifier verifier deadline

/-- Totalize an NP verifier while keeping its original cap on the encoded pair.
The checker's runtime has its own polynomial bound. -/
theorem np_has_total_certificate_checker {encoding : InputEncoding} {language : Language}
    (accepting : NP encoding language) :
    ∃ cap : PolynomialClock, ∃ verified : Language,
      HasTimeDecider .polynomial encoding verified ∧
      ∀ n, language n ↔ ∃ certificate,
        encoding.size (Nat.pair n certificate) ≤ cap.budget (encoding.size n) ∧
        verified (Nat.pair n certificate) :=
  Proofs.Computability.Complexity.npHasTotalCertificateChecker accepting

/-- Both formulations use the same encoded-pair cap. Clocked simulation
supplies the total verifier's runtime bound. -/
theorem np_iff_hasTotalPolynomialVerifier {encoding : InputEncoding} {language : Language} :
    NP encoding language ↔ HasTotalPolynomialVerifier encoding language :=
  ⟨np_has_total_certificate_checker, Proofs.Computability.Complexity.npOfTotalPolynomialVerifier⟩

theorem HasPolynomialCertificate.toNP {encoding : InputEncoding} {language : Language}
    (accepting : HasPolynomialCertificate encoding language) : NP encoding language :=
  let ⟨verifier, clock, specification⟩ := accepting
  ⟨verifier, clock, clock, specification⟩

theorem hasTotalPolynomialVerifier_of_np_total {encoding : InputEncoding} {language : Language}
    (total : NP_total encoding language) : HasTotalPolynomialVerifier encoding language :=
  let ⟨verifier, clock, verified, runs, specification⟩ := total
  ⟨clock, verified, ⟨verifier, clock, runs⟩, specification⟩

/-- Recover the original same-clock accepting certificate specification. -/
theorem hasPolynomialCertificate_of_np_total {encoding : InputEncoding} {language : Language}
    (total : NP_total encoding language) : HasPolynomialCertificate encoding language :=
  Proofs.Computability.Complexity.hasPolynomialCertificateOfNPTotal total

theorem np_total_subset_np {encoding : InputEncoding} {language : Language}
    (total : NP_total encoding language) : NP encoding language :=
  (hasPolynomialCertificate_of_np_total total).toNP

theorem SpaceDecider.decide_correct {encoding : InputEncoding} {language : Language}
    (decider : SpaceDecider encoding language) (n : Nat) :
    decider.machine.decide (decider.clock.budget (encoding.size n)) (decider.count n)
        (decider.initial n) = true ↔ language n := by
  rw [Machine.decide_eq_true_iff (decider.capBound n)]
  constructor
  · rintro ⟨length, final, run⟩
    exact (decider.correct n length final run.1 run.2.1).mp run.2.2
  · intro languageN
    obtain ⟨length, final, run, halted⟩ := decider.total n
    refine ⟨length, final, ?_⟩
    exact ⟨run, halted, (decider.correct n length final run halted).mpr languageN⟩

private def complementMachine {Config : Type} (machine : Machine Config) : Machine Config where
  step := machine.step
  accept config := !machine.accept config
  space := machine.space

private theorem complement_acceptingRun_iff {Config : Type} (machine : Machine Config)
    {cap length : Nat} {source final : Config} :
    (complementMachine machine).AcceptingRun cap length source final ↔
      machine.RespectsCap cap length source final ∧
        machine.step final = none ∧ machine.accept final = false := by
  constructor
  · rintro ⟨run, halted, accepted⟩
    refine ⟨?_, halted, ?_⟩
    · cases machine
      exact run
    · cases h : machine.accept final <;> simp [complementMachine, h] at accepted ⊢
  · rintro ⟨run, halted, rejected⟩
    refine ⟨?_, halted, ?_⟩
    · cases machine
      exact run
    · cases h : machine.accept final
      · simp [complementMachine, h]
      · simp [h] at rejected

theorem pspace_complement {encoding : InputEncoding} {language : Language}
    (space : PSPACE encoding language) : PSPACE encoding (fun n => ¬ language n) := by
  obtain ⟨decider⟩ := space
  let machine' := complementMachine decider.machine
  let result : SpaceDecider encoding (fun n => ¬ language n) :=
    { Config := decider.Config
      machine := machine'
      initial := decider.initial
      clock := decider.clock
      count := decider.count
      capBound := fun n => decider.capBound n
      total := fun n => by
        obtain ⟨length, final, run, halted⟩ := decider.total n
        exact ⟨length, final, run, halted⟩
      correct := fun n length final run halted => by
        have original := decider.correct n length final run halted
        change (!decider.machine.accept final = true ↔ ¬ language n)
        cases h : decider.machine.accept final
        · simpa [h] using original
        · have member : language n := original.mp h
          simp [member] }
  exact ⟨result⟩

end Silmaril.Computability.Complexity
