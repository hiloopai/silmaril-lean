module

public import Silmaril.Calculi.SSABridge.Dataflow.Counter

/-! # Snapshot and sequential counter computations -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs.Dataflow

open SSABridge.Dataflow SSABridge.Dataflow.Counter Isotope
open LetParIter.While.Counter (M pairing snapshot)

private def next : M Int := pure (0 : Int) >>= fun _ s => pure (s, s + 1)

private theorem next_run (s : Int) : next.run s = pure (s, s + 1) := by
  unfold next
  rw [pure_bind]
  rfl

private theorem snapshot_run (s : Int) :
    (snapshot next next).run s = pure ((s, s), s + 1 + (s + 1) - s) := by
  change (next.run s >>= fun a => next.run s >>= fun b => pure ((a.1, b.1), a.2 + b.2 - s)) = _
  simp only [next_run, pure_bind]

theorem concurrent_run : run concurrent = Part.some (0, 2) := by
  change ((id <$> snapshot next next) >>= fun p => pure p.2).run 0 = _
  simp only [id_map, StateT.run_bind, snapshot_run, StateT.run_pure, pure_bind]
  rfl

theorem serial_run : run serial = Part.some (1, 2) := by
  change (Elgot.ParallelPairing.bindPair next next >>= fun p => pure p.2).run 0 = _
  simp only [Elgot.ParallelPairing.bindPair, StateT.run_bind, next_run, StateT.run_pure, pure_bind]
  rfl

theorem fork_ne_serial : ¬ LetParIter.Equiv false .nil concurrent.typing serial.typing := by
  intro h
  let _ := types
  let _ := instructions
  have eq : run concurrent = run serial := congrArg (fun m : M Int => m.run 0)
    (LetParIter.sound (ε := Bool) pairing h _ _)
  rw [concurrent_run, serial_run] at eq
  simp at eq

end Silmaril.Calculi.SSABridge.Proofs.Dataflow
