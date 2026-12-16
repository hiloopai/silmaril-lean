module

public import Silmaril.SSA.Refinement.ClosedOutcomes.Examples.Choice
import Silmaril.Proofs.SSA.Refinement.ClosedOutcomes.Examples.Parallel

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.4, 4.6,
revision `865fa836e3bbe72b85a7368a80407a1c2f2f4c3c`.
Silmaril countermodels for the role of I0. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace SSA.Refinement.ClosedOutcomes.Examples

open Nom SepAlg Pool
open scoped ProdAlg Pointwise
open Observations.Examples (World sem)

attribute [local instance] tokens parts

variable {D : Finset ℕ} {d : Program} {t : ℕ}
variable {E' : Pool.Env ℕ World PUnit (Val ℕ)} {T : Tbl ℕ World PUnit} {o : Option PUnit}
  {u v : E'.Q}

/-- Neither base action consults the frame. Locality permits a defined empty action. -/
theorem localAct (a : sig.Act) : machine.LocalAct a :=
  Proofs.localAct a

/-- Both forked programs are safe, with no child returns and no main stop. -/
theorem safe_parallel (hc : d = blocked.thrF ∨ d = ⊥) : SafeRetRev machine sem D (parallel d) emp :=
  Proofs.safe_parallel hc

/-- A fork reaches an empty child action and an actual step by the parent. -/
theorem siblings :
    ∃ K σ z, GStep machine sem emp {0} (initial (parallel blocked.thrF)) {1} K σ ∧
      FitsAt sem σ emp z ∧ DeadlockOutcomes.EmptyAction machine σ z.1 ∧
      ∃ p r, σ.pool.val 0 = some (tick, p) ∧ σ.pool.val 1 = some (blocked.thrF, r) ∧
        GStep machine sem emp K σ ∅ K (σ.setThr 0 ⊥ p) :=
  Proofs.siblings

/-- In every admissible environment the parent can proceed or is at bottom. -/
theorem parallel_not_stuck (hc : d = blocked.thrF ∨ d = ⊥) [MulAction (FinPerm ℕ) E'.Q]
    (he : Start E' D T t (emp : Part ℕ World PUnit) o u) (ho : StopOk sem (fun _ => ∅) o)
    (hf : Fits sem (Cfg.one T t (parallel d) emp o) (E'.part u)) :
    ¬ StuckAt machine sem E' D (Cfg.one T t (parallel d) emp o) u v :=
  Proofs.parallel_not_stuck hc he ho hf

/-- Counterexample to P5 without I0, even at the initial empty resource. -/
theorem scheduler_only :
    .deadlock ∈ observed machine (parallel blocked.thrF) .absent ∧
      ¬ StuckAt machine sem idle {0} (initial (parallel blocked.thrF)) .unit .unit :=
  Proofs.scheduler_only

/-- Replacing the blocked child by bottom removes scheduler blocking. -/
theorem upper_not_blocked : .deadlock ∉ observed machine (parallel ⊥) .absent :=
  Proofs.upper_not_blocked

/-- All five observations transfer, with safety on both sides. -/
theorem parallel_order (D : Finset ℕ) :
    Observations.Order machine sem {Observations.dead} (fun _ => ∅) D
      (parallel blocked.thrF) (parallel ⊥) emp :=
  Proofs.parallel_order D

/-- Both schedules admit divergence from the empty world. -/
theorem both_diverge :
    .diverge ∈ observed machine (parallel blocked.thrF) .absent ∧
      .diverge ∈ observed machine (parallel ⊥) .absent :=
  Proofs.both_diverge

/-- Counterexample to P6 without I0, despite the five-clause comparison. -/
theorem not_subset :
    ¬ observed machine (parallel blocked.thrF) .absent ⊆ observed machine (parallel ⊥) .absent :=
  Proofs.not_subset

end SSA.Refinement.ClosedOutcomes.Examples
