module

public import Silmaril.SSA.KrishnaswamiRunEffects.Blocking.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunEffects.Blocking

/-!
# Determinacy allows a blocked branch without I0

Silmaril proofs of **Neel Krishnaswami**'s *ssa-v2* §7.10 (L10).
The machine satisfies the other hypotheses of `nb_of_author_det`.
See `docs/ssa/ssa-v2/krishnaswami-run-effects.md`.
-/

public section
namespace SSA.RunEffects.Blocking

open Nom

theorem equivariant : machine.Equivariant := Proofs.equivariant

theorem noInvent : machine.NoInvent := Proofs.noInvent

theorem localAct (a : sig.Act) : machine.LocalAct a := Proofs.localAct a

theorem wait_blocks (w : Heap ℕ) : machine.step wait w = some ∅ := rfl

/-- Blocking contributes no element to the outcome set. -/
theorem oneOut_blocked (w : Heap ℕ) : machine.OneOut program w ∧ machine.Blocked program w :=
  ⟨Proofs.oneOut w, Proofs.blocked w⟩

theorem valid (D : Finset ℕ) (p : Part ℕ (Heap ℕ) PUnit) :
    Pool.ValidRuns machine sem (fun _ => Set.univ) (fun _ => ∅) D thread p :=
  Proofs.valid D p

/-- A single thread, the empty table and a stationary observer suffice.
Enlarging the reservation cannot remove the deadlock. -/
theorem det_not_nb (D : Finset ℕ) :
    Pool.DetR machine sem D thread emptyPart ∧ ¬ Pool.NbR machine sem (fun _ => ∅) D thread emptyPart :=
  ⟨Proofs.det D emptyPart, Proofs.not_nb D⟩

end SSA.RunEffects.Blocking
