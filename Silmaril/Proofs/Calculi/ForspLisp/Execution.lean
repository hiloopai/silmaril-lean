module

public import Silmaril.Proofs.Calculi.ForspLisp.Transition

/-! # Iteration, setup and the link to the public Forsp machine -/

public section
namespace Silmaril.Calculi.ForspLisp.Proofs
open Host

variable {p : Profile} {xs ys zs : Stack} {go : Bool} {m : Nat}

theorem iteration (he : effect p Program.loop initial xs = some (go, ys))
    (tail : if go then Returns p body bindings (self :: ys) zs m else ys = zs) :
    Returns p body bindings (self :: xs) zs (m + (3 + Program.loop.cost)) := by
  obtain ⟨i, hi, σ, h⟩ := simulate ready he tail
  exact ⟨i + 3, by omega, σ, saved (primitives .pop) h⟩

theorem loop (p : Profile) (n : Nat) (s : State) :
    Returns p body bindings [self, .data (.state s), .data (.fuel n)]
      [.data (.state (run p n s))] ((n + 1) * (3 + Program.loop.cost)) := by
  induction n generalizing s with
  | zero =>
    simpa only [run, Nat.zero_add, Nat.one_mul] using
      iteration (m := 0) (loopZero p initial s) rfl
  | succ n ih =>
    rw [run, Nat.succ_mul]
    split
    · exact iteration (loopFinal p initial (n + 1) s ‹_›) rfl
    · exact iteration (loopNext p initial n s (by simp_all)) (ih (step p s))

theorem boot (p : Profile) (n : Nat) (s : State) :
    ∃ i ≤ 10 + (n + 1) * (3 + Program.loop.cost),
      Exec p interpreter bindings [.data (.state s), .data (.fuel n)] i
        (.done ⟨initial, [.data (.state (run p n s))], ()⟩) := by
  obtain ⟨i, hi, _, h⟩ := loop p n s
  refine ⟨i + 10, by omega, ?_⟩
  exact thunk rfl (saved (primitives .pop)
    (loaded (ready.2 .push) ready.1 (invoked (by decide) ready.1 h)))

theorem fromStart (p : Profile) (n : Nat) (e : Datum) :
    ∃ i ≤ budget n, Forsp.Runs rules (Forsp.graph (handler p)) i (start n e)
      (.done ⟨initial, [.data (.state (run p n (.start e)))], ()⟩) := by
  obtain ⟨i, hi, h⟩ := boot p n (.start e)
  refine ⟨i + 6, by unfold budget; omega, ?_⟩
  exact quoted (quoted (quoted (quoted (prim (primitives (.word .mkEval)) rfl h))))

theorem fromState (p : Profile) (n : Nat) (s : State) :
    ∃ i ≤ budget n, Forsp.Runs rules (Forsp.graph (handler p)) i (resume n s)
      (.done ⟨initial, [.data (.state (run p n s))], ()⟩) := by
  obtain ⟨i, hi, h⟩ := boot p n s
  exact ⟨i + 2, by unfold budget; omega, quoted (quoted h)⟩

end Silmaril.Calculi.ForspLisp.Proofs
