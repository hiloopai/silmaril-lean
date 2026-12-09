module

public import Silmaril.Computability.Complexity.SetComputable
public import Silmaril.Computability.Complexity.Thms
public import Silmaril.Computability.Complexity.SetThms

@[expose] public section

namespace Silmaril.Computability.Complexity

open Silmaril.Computability
open Silmaril.Computability.UniformHaltingClock
open Silmaril.Computability.Complexity.ClassSet

/-! A bounded simulator contract for the finite TM2 decider model. The
simulator is an actual total Boolean function on an exact Nat input and a
supplied transition budget. Its specification charges only accepting first
halts within that budget, including malformed inputs and timeouts. -/

structure EffectiveBoundedDecider (kind : ClockKind) (encoding : InputEncoding)
    (program : Program) (clock : PolynomialClock) where
  run : Nat → Bool
  computable : Computable run
  spec : ∀ n, run n = true ↔
    ∃ steps, program.Returns encoding n true steps ∧
      steps ≤ kind.budget clock (encoding.size n)

theorem computableSet_of_effectiveBoundedDecider
    {kind : ClockKind} {encoding : InputEncoding} {language : Language} {program : Program}
    {clock : PolynomialClock} (decides : ∀ n, ∃ result steps,
      program.Returns encoding n result steps ∧
        steps ≤ kind.budget clock (encoding.size n) ∧
        (result = true ↔ language n))
    (simulator : EffectiveBoundedDecider kind encoding program clock) :
    ComputableSet {n | language n} := by
  refine ⟨simulator.run, simulator.computable, fun n => ?_⟩
  rw [simulator.spec]
  constructor
  · rintro ⟨acceptingSteps, accepting, acceptingBound⟩
    obtain ⟨result, steps, returns, bound, specification⟩ := decides n
    have resultEq : true = result :=
      Program.Returns.result_unique accepting returns
    exact specification.mp resultEq.symm
  · intro languageN
    obtain ⟨result, steps, returns, bound, specification⟩ := decides n
    have resultEq : result = true := specification.mpr languageN
    exact ⟨steps, resultEq ▸ returns, bound⟩

theorem exptime_subset_COMPUTABLE_of_effectiveBoundedDecider
    (effective : ∀ program clock, EffectiveBoundedDecider .exponential .binary program clock) :
    ClassSet.EXPTIME ⊆ ClassSet.COMPUTABLE := by
  intro language member
  obtain ⟨program, clock, decides⟩ := member
  exact computableSet_of_effectiveBoundedDecider decides (effective program clock)

theorem p_subset_COMPUTABLE_of_effectiveBoundedDecider
    (effective : ∀ program clock, EffectiveBoundedDecider .exponential .binary program clock) :
    ClassSet.P ⊆ ClassSet.COMPUTABLE := by
  intro language member
  exact exptime_subset_COMPUTABLE_of_effectiveBoundedDecider effective
    (P_subset_EXPTIME member)

end Silmaril.Computability.Complexity
