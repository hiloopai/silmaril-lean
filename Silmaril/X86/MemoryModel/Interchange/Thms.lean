module

public import Silmaril.X86.MemoryModel.Interchange.Defs
public import Silmaril.X86.MemoryModel.OpAx.Defs
import Silmaril.X86.MemoryModel.OpAx.Thms
import Silmaril.X86.MemoryModel.Lattice.Thms
import Silmaril.X86.MemoryModel.Litmus.Models.Thms
import Silmaril.Proofs.X86.MemoryModel.Interchange.Laws

public section

namespace Silmaril.X86.MemoryModel.Interchange

open Silmaril.Memory (Concurrent Execution shuffles)
open Silmaril.X86.MemoryModel.Axiomatic

universe u v

/-- A concatenated execution can be split at the exact state between its traces. -/
theorem execution_append_iff {S : Type u} {L : Type v} {step : S → L → S → Prop}
    {s t : S} {xs ys : List L} :
    Execution step s (xs ++ ys) t ↔
      ∃ middle, Execution step s xs middle ∧ Execution step middle ys t :=
  Proofs.execution_append_iff

/-- Existentially hiding the final state recovers the repository's parallel judgement. -/
theorem exists_interleaved_iff_concurrent {S : Type u} {L : Type v}
    {step : S → L → S → Prop} {s : S} {xs ys : List L} :
    (∃ t, Interleaved step s xs ys t) ↔ Concurrent step s xs ys :=
  ⟨fun ⟨t, trace, hm, he⟩ => ⟨trace, hm, t, he⟩,
   fun ⟨trace, hm, t, he⟩ => ⟨t, trace, hm, he⟩⟩

/-- Staging restricts the schedules of the lane-wise sequences. The final state is retained
exactly, so any observation of that state also satisfies the inclusion. -/
theorem staged_interleaved {S : Type u} {L : Type v} {step : S → L → S → Prop}
    {s t : S} {a b c d : List L} (h : Staged step s a b c d t) :
    Interleaved step s (a ++ c) (b ++ d) t :=
  Proofs.staged_interleaved h

theorem interleaved_nil_left {S : Type u} {L : Type v}
    {step : S → L → S → Prop} {s t : S} {ys : List L} :
    Interleaved step s [] ys t ↔ Execution step s ys t := by
  simp [Interleaved, shuffles]

theorem interleaved_nil_right {S : Type u} {L : Type v}
    {step : S → L → S → Prop} {s t : S} {xs : List L} :
    Interleaved step s xs [] t ↔ Execution step s xs t := by
  cases xs <;> simp [Interleaved, shuffles]

/-- Erasing the added phase requirements preserves the original RA consistency. -/
theorem raStaged_le_ra (phase : Ev → Nat) : Lattice.Model.Le (RaStaged phase) Lattice.ra :=
  Proofs.raStaged_le_ra phase

/-- When the proposed phase edges already follow from happens-before, staging
leaves candidate consistency unchanged. In particular this covers a constant phase. -/
theorem raStaged_iff_of_hb {x : Exec} {phase : Ev → Nat}
    (ordered : ∀ a b : Fin x.n, phase (x.ev a) < phase (x.ev b) → x.Hb a b) :
    RaStaged phase x ↔ x.Ra :=
  Proofs.raStaged_iff_of_hb ordered

theorem raStaged_constant_iff (x : Exec) (p : Nat) :
    RaStaged (fun _ => p) x ↔ x.Ra :=
  raStaged_iff_of_hb fun _ _ h => (Nat.lt_irrefl p h).elim

/-- Preserve the final state when the phase requirements are erased from the axiomatic model. -/
theorem axReach_raStaged_ra {t : Litmus.Test} {T : List (List Litmus.XTrace)}
    {f : Litmus.Final} (phase : Ev → Nat) :
    Litmus.AxReach t T (RaStaged phase) f → Litmus.AxReach t T Exec.Ra f :=
  Litmus.axReach_mono (raStaged_le_ra phase)

/-- TSO-to-RA inclusion also preserves final states over a fixed test and trace domain. -/
theorem axReach_tso_ra {t : Litmus.Test} {T : List (List Litmus.XTrace)} {f : Litmus.Final} :
    Litmus.AxReach t T Exec.Tso f → Litmus.AxReach t T Exec.Ra f :=
  Litmus.axReach_mono Lattice.tso_le_ra

/-- A complete FIFO run in the domain of the operational-to-axiomatic theorem
has an RA explanation with its locked instruction pairs retained. -/
theorem run_explains_ra_paired {P : List (List (Tso.XEvent Nat))}
    (hT : OpAx.ThreadsOk P) (hC : OpAx.ThreadCells P)
    {init : Tso.Mem} {s : Tso.XState Nat} (h : OpAx.Run P init s) :
    ∃ x, OpAx.Explains Exec.Ra P init s x ∧ OpAx.RmwPaired x := by
  obtain ⟨x, hx, hp⟩ := OpAx.run_explains_tso_paired hT hC h
  exact ⟨x, hx.mono Lattice.tso_le_ra, hp⟩

end Silmaril.X86.MemoryModel.Interchange
