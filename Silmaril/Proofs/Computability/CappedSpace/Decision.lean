module

public import Silmaril.Computability.CappedSpace.Defs
import Mathlib.Data.Fintype.Card

public section

namespace Silmaril.Proofs.Computability.CappedSpace

open Silmaril.Computability.CappedSpace (Machine)
open Silmaril.Semantics.Operational (StepsN)

variable {Config : Type*} {machine : Machine Config} {cap length : Nat} {source final : Config}

theorem respectsCap_iff :
    machine.RespectsCap cap length source final ↔
      StepsN machine.Step length source final ∧
        ∀ n current, n ≤ length → StepsN machine.Step n source current → machine.space current ≤ cap := by
  constructor
  · rintro ⟨path, last⟩
    induction path with
    | nil source =>
      refine ⟨.nil source, ?_⟩
      intro n current within initialPath
      cases initialPath with
      | nil => exact last
      | cons _ _ => exact (Nat.not_succ_le_zero _ within).elim
    | cons edge tail ih =>
      obtain ⟨path, all⟩ := ih last
      refine ⟨.cons edge.1 path, ?_⟩
      intro n current within initialPath
      cases initialPath with
      | nil => exact edge.2
      | cons first rest =>
        cases Option.some.inj (edge.1.symm.trans first)
        exact all _ _ (Nat.le_of_succ_le_succ within) rest
  · rintro ⟨path, all⟩
    induction path with
    | nil source => exact ⟨.nil source, all _ _ (Nat.le_refl _) (.nil source)⟩
    | cons edge tail ih =>
      obtain ⟨path, last⟩ := ih (fun n current within initialPath =>
        all _ _ (Nat.succ_le_succ within) (.cons edge initialPath))
      exact ⟨.cons ⟨edge, all _ _ (Nat.zero_le _) (.nil _)⟩ path, last⟩

private theorem simulate_succ_of_step {fuel : Nat} {target : Config}
    (within : machine.space source ≤ cap) (edge : machine.step source = some target) :
    machine.simulate cap source (fuel + 1) = machine.simulate cap target fuel := by
  rw [Machine.simulate, ite_eq_left within, edge]

private theorem simulate_sound {fuel : Nat} (run : machine.simulate cap source fuel = true) :
    ∃ length final, length ≤ fuel ∧ machine.AcceptingRun cap length source final := by
  induction fuel generalizing source with
  | zero =>
    by_cases within : machine.space source ≤ cap
    · cases edge : machine.step source with
      | none =>
        exact ⟨0, source, Nat.le_refl _, ⟨.nil source, within⟩, edge,
          by simpa [Machine.simulate, within, edge] using run⟩
      | some target => simp [Machine.simulate, within, edge] at run
    · simp [Machine.simulate, within] at run
  | succ fuel ih =>
    by_cases within : machine.space source ≤ cap
    · cases edge : machine.step source with
      | none =>
        exact ⟨0, source, Nat.zero_le _, ⟨.nil source, within⟩, edge,
          by simpa [Machine.simulate, within, edge] using run⟩
      | some target =>
        obtain ⟨length, final, enough, ⟨path, last⟩, halted, accepted⟩ :=
          ih (source := target) (simulate_succ_of_step within edge ▸ run)
        exact ⟨length + 1, final, Nat.succ_le_succ enough,
          ⟨.cons ⟨edge, within⟩ path, last⟩, halted, accepted⟩
    · simp [Machine.simulate, within] at run

private theorem simulate_complete {fuel : Nat} (run : machine.AcceptingRun cap length source final)
    (enough : length ≤ fuel) : machine.simulate cap source fuel = true := by
  rcases run with ⟨⟨path, last⟩, halted, accepted⟩
  induction path generalizing fuel with
  | nil source =>
    cases fuel <;> simp [Machine.simulate, last, halted, accepted]
  | cons edge tail ih =>
    obtain ⟨next, within⟩ := edge
    cases fuel with
    | zero => exact (Nat.not_succ_le_zero _ enough).elim
    | succ fuel =>
      rw [simulate_succ_of_step within next]
      exact ih (Nat.le_of_succ_le_succ enough) last halted accepted

theorem simulate_eq_true_iff {fuel : Nat} : machine.simulate cap source fuel = true ↔
    ∃ length final, length ≤ fuel ∧ machine.AcceptingRun cap length source final :=
  ⟨simulate_sound, fun ⟨_, _, enough, run⟩ => simulate_complete run enough⟩

/-- Determinism forces two suffixes from the same configuration to reach
their halt after the same number of steps. -/
private theorem halt_length_unique {otherLength : Nat} {otherFinal : Config}
    (path : StepsN (machine.CappedStep cap) length source final) (halted : machine.step final = none)
    (other : StepsN (machine.CappedStep cap) otherLength source otherFinal)
    (otherHalted : machine.step otherFinal = none) : length = otherLength := by
  induction path generalizing otherLength otherFinal with
  | nil source =>
    cases other with
    | nil => rfl
    | cons edge _ => exact (Option.some_ne_none _ (edge.1.symm.trans halted)).elim
  | cons first tail ih =>
    cases other with
    | nil => exact (Option.some_ne_none _ (first.1.symm.trans otherHalted)).elim
    | cons second rest =>
      cases Option.some.inj (first.1.symm.trans second.1)
      exact congrArg Nat.succ (ih halted rest otherHalted)

/-- Index the configurations of a cap-respecting trace by remaining steps. -/
private theorem suffixes (path : StepsN (machine.CappedStep cap) length source final)
    (last : machine.space final ≤ cap) :
    ∃ configs : Fin (length + 1) → {c : Config // machine.space c ≤ cap},
      ∀ i, StepsN (machine.CappedStep cap) i.val (configs i).val final := by
  induction path with
  | nil source =>
    refine ⟨fun _ => ⟨source, last⟩, fun i => ?_⟩
    have zero : i.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
    rw [zero]
    exact .nil source
  | @cons length source next final edge tail ih =>
    obtain ⟨configs, suffix⟩ := ih last
    let positions : Fin (length + 1 + 1) → {c : Config // machine.space c ≤ cap} :=
      Fin.lastCases ⟨source, edge.2⟩ configs
    refine ⟨positions, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => simpa [positions] using StepsN.cons edge tail
    | cast j => simpa [positions] using suffix j

theorem length_succ_le_of_halt {count : Nat} (bound : machine.CapBound cap count)
    (run : machine.RespectsCap cap length source final) (halted : machine.step final = none) :
    length + 1 ≤ count := by
  obtain ⟨encode, injective⟩ := bound
  obtain ⟨configs, suffix⟩ := suffixes run.1 run.2
  have distinct : Function.Injective configs := by
    intro i j same
    have path := suffix j
    rw [← same] at path
    exact Fin.ext (halt_length_unique (suffix i) halted path halted)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (injective.comp distinct)

theorem decide_eq_true_iff {count : Nat} (bound : machine.CapBound cap count) :
    machine.decide cap count source = true ↔ ∃ length final, machine.AcceptingRun cap length source final := by
  rw [Machine.decide, simulate_eq_true_iff]
  refine ⟨fun ⟨length, final, _, run⟩ => ⟨length, final, run⟩, ?_⟩
  rintro ⟨length, final, run⟩
  have fits := length_succ_le_of_halt bound run.1 run.2.1
  exact ⟨length, final, by omega, run⟩

end Silmaril.Proofs.Computability.CappedSpace
