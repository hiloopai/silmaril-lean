module

public import Silmaril.Machine.MemInterface.V2.Sail.RA.Litmus.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RA.Litmus.Publication
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RA.Litmus.Readers

/-! Positive and negative tests for the Sail handler and its underlying byte semantics. -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.RA.Litmus

open V2.X86 Silmaril.X86.MemoryModel.Tso
open Silmaril.X86.MemoryModel.Tso.Litmus (zeroMem)

/-- A control graph with actual successful requests distinguishes the two
models when the interleaving of the readers is visible. -/
theorem new_then_old_allowed : Runs readers start finished zeroMem newThenOld
    (writeMem zeroMem 0 [1]) :=
  Proofs.new_then_old_allowed

theorem new_then_old_forbidden (v : XState Nat) :
    ¬ Visible.Runs (readers.run Control.tso XFlush) (start, xembed zeroMem)
      newThenOld (finished, v) :=
  Proofs.new_then_old_forbidden v

/-- Without drainage, the shared heap can still be the initial heap. -/
theorem undrained_counterexample :
    (∃ v, Visible.Runs (readers.run Control.tso XFlush) (start, xembed zeroMem)
      [.store 0 0 [1]] (written, v) ∧ v.memory = zeroMem) ∧
    ¬ Runs readers start written zeroMem [.store 0 0 [1]] zeroMem :=
  Proofs.undrained_counterexample

/-- Acquiring the flag precludes stale data, for every choice of stamps. -/
theorem publication_forbidden (s : State Nat) :
    ¬ Execution Step (initial zeroMem) stalePublication s :=
  Proofs.publication_forbidden s

theorem fenced_stale_forbidden (s : State Nat) :
    ¬ Execution Step (initial zeroMem)
      [.store 0 0 [1, 2], .fence 0, .fence 1, .load 1 1 [0]] s :=
  Proofs.fenced_stale_forbidden s

theorem mixed_forwarding :
    ∃ s : State Nat, Execution Step (initial zeroMem)
      [.store 0 0 [1], .store 1 0 [2, 3], .load 0 0 [1, 3]] s ∧
      finalMem s 0 = some 1 ∧ finalMem s 1 = some 3 :=
  Proofs.mixed_forwarding

theorem tso_subset_sb (p : Silmaril.Semantics.While.PProgram Bool UInt8 X86FenceKind) :
    StoreBuffering.tsoOutcomes p ⊆ sbOutcomes p :=
  Proofs.tso_subset_sb p

/-- After projecting to load replies, RA still strictly extends SC on SB. -/
theorem sb_strict : StoreBuffering.scOutcomes StoreBuffering.program ⊂
    sbOutcomes StoreBuffering.program :=
  ⟨(StoreBuffering.sc_subset_tso _).trans (tso_subset_sb _),
    fun h => StoreBuffering.sc_forbidden (h (tso_subset_sb _ StoreBuffering.tso_allowed))⟩

end Silmaril.Machine.MemInterface.V2.Sail.RA.Litmus
