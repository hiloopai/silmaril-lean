module

public import Silmaril.Logic.Institution.Solving.Nonhalting.Defs
public import Mathlib.Computability.Halting

public section

namespace Silmaril.Proofs.Logic.Institution.Solving.Nonhalting

open Silmaril.Logic
open Silmaril.Logic.Institution
open Silmaril.Logic.Institution.Solving.Nonhalting
open Nat.Partrec (Code)

theorem no_computable_sat_decider :
    ¬ ∃ f : Code → Bool, Computable f ∧ ∀ c, f c = true ↔ room.Satisfiable (sentences c) := by
  rintro ⟨f, computable, correct⟩
  have sat : ComputablePred (fun c => room.Satisfiable (sentences c)) :=
    ComputablePred.computable_iff.mpr ⟨f, computable, funext fun c => propext (correct c).symm⟩
  exact ComputablePred.halting_problem 0 (sat.not.of_eq unsatisfiable_iff_halts)

theorem no_computable_unsat_decider :
    ¬ ∃ f : Code → Bool, Computable f ∧ ∀ c, f c = true ↔ room.Unsatisfiable (sentences c) := by
  rintro ⟨f, computable, correct⟩
  have unsat : ComputablePred (fun c => room.Unsatisfiable (sentences c)) :=
    ComputablePred.computable_iff.mpr ⟨f, computable, funext fun c => propext (correct c).symm⟩
  exact ComputablePred.halting_problem 0 (unsat.of_eq unsatisfiable_iff_halts)

theorem checkRefutation_isSome_iff (c : Code) (w : HaltWitness) :
    (checkRefutation c w).isSome = true ↔ c.evaln w.fuel 0 = some w.output := by
  unfold checkRefutation Room.checkUnsat SoundChecker.certify
  split <;> rename_i h <;> simpa [checker] using h

theorem refuteWithin_isSome_iff (c : Code) (fuel : Nat) :
    (refuteWithin c fuel).isSome = true ↔ (c.evaln fuel 0).isSome = true := by
  unfold refuteWithin
  cases h : c.evaln fuel 0 with
  | none => rfl
  | some output => simpa using (checkRefutation_isSome_iff c ⟨fuel, output⟩).mpr h

theorem refuteWithin_eventually {c : Code} (h : room.Unsatisfiable (sentences c)) :
    ∃ bound, ∀ fuel ≥ bound, (refuteWithin c fuel).isSome = true := by
  obtain ⟨output, hout⟩ := Part.dom_iff_mem.mp ((unsatisfiable_iff_halts c).mp h)
  obtain ⟨bound, hb⟩ := Code.evaln_complete.mp hout
  refine ⟨bound, fun fuel hle => (refuteWithin_isSome_iff c fuel).mpr ?_⟩
  have heval : c.evaln fuel 0 = some output := Code.evaln_mono hle hb
  simp [heval]

end Silmaril.Proofs.Logic.Institution.Solving.Nonhalting
