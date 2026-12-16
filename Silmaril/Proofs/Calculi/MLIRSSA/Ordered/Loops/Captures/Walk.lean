module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Walk.Defs

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Walk.Proofs

open Traces (observes start first_iff_poll)

private theorem call {q : Traces.Config counted (row Outputs)} {a : Traces.Request counted}
    {k : Traces.Reply counted a → Traces.Config counted (row Outputs)} {es last}
    (h : Traces.poll 10 q = .inl (.ask a k))
    (more : observes (k (Traces.respond counter a)) (.after es last)) :
    observes q (.after (⟨a, Traces.respond counter a⟩ :: es) last) := by
  obtain ⟨endAt, path, stop⟩ := more
  exact ⟨endAt, .stepL (Traces.step_of_poll h rfl) path, stop⟩

theorem visits :
    observes (start counted (close program) (input counted (args 10 3 2 true)) (0 : Nat)) expected := by
  iterate 6 refine call rfl ?_
  exact ⟨_, .refl, (first_iff_poll _ _).2 ⟨12, rfl⟩⟩

private theorem stops_early :
    observes (start counted (close wrong) (input counted (args 10 3 2 true)) (0 : Nat)) premature := by
  iterate 2 refine call rfl ?_
  exact ⟨_, .refl, (first_iff_poll _ _).2 ⟨12, rfl⟩⟩

theorem rejected : ¬ SSA.Eqv (lower wrong) (lower program) := by
  apply reject_candidate counted program (args 10 3 2 true) (0 : Nat) (lower wrong) expected
  intro eq
  have known := eq.mpr ((machine_iff _ _ _ _ _).1 visits)
  have same := (Traces.deterministic_iff stops_early expected).mp known
  have count := congrArg List.length (Traces.Observation.after.inj same).1
  cases count

open Silmaril.MLIR

private def one (a : BitVec 8) : Arith.Env [i8] := .cons a .nil

private theorem no_progress (n : Nat) :
    (loop .here).runLoop arith (args 10 3 0 true) (one 13) n (one 10) = none := by
  match n with
  | 0 | 1 => rfl
  | n + 2 => exact no_progress n

theorem diverges : program.Diverges arith (args 10 3 0 true) := by
  intro n
  match n with
  | 0 | 1 => rfl
  | n + 2 =>
    change ((loop .here).runLoop arith (args 10 3 0 true) (one 13) n (one 10)).bind _ = _
    rw [no_progress]; rfl

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Walk.Proofs
