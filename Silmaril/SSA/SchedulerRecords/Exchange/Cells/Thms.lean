module

public import Silmaril.SSA.SchedulerRecords.Exchange.Cells.Defs
public import Silmaril.SSA.SchedulerRecords.Exchange.Thms
public import Silmaril.SSA.BasePreservation.Escape.Defs
import Silmaril.Proofs.SSA.SchedulerRecords.Cells

/-! # Two heaps that require opposite orders of the same replies

Independent client of Neel Krishnaswami's record and heap rules.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`.
-/

public section
namespace SSA.SchedulerRecords.Exchange.Cells
open Ref BasePreservation.Escape RuleCorrespondence
local notation "H" => Der (baseSpecs ℕ) (HeapTypicality.effects ℕ)

theorem sample (m n : ℕ) : heap m n ∈ (cells m n).sat (((), 9), 6) := Proofs.sample m n

/-- Both programs are total on any two such cells. -/
theorem total (m n : ℕ) (read : Bool) : Proven (.lab .tot exits (term read) (record m n .none)) :=
  Proofs.total m n read

/-- Both supplied equations use the original heap table. -/
theorem side (flip : Bool) (φ : Fx) :
    H (.eqLab exits (term true) (term false) (record (if flip then 1 else 0) (if flip then 0 else 1) φ)) :=
  Proofs.side flip φ

/-- Returns 2 and 3 distinguish the two constant reply sequences from the mixed pairs. -/
theorem counts : Counts ((cells 0 1).or (cells 1 0)) (tail true) (tail false) := Proofs.counts

/-- Apply meet even though no one matching works on the union. -/
theorem joined (φ ψ : Fx) :
    H (.eqLab exits (term true) (term false) ((record 0 1 φ).meet (record 1 0 ψ))) :=
  Exchange.meet (Proofs.finite true) (Proofs.finite false) counts (side false φ) (side true ψ)

/-- Fix the environment and argument. Each possible order fails on one heap. -/
theorem neither :
    ¬ Aligned (tail true) (tail false) (((), 9), 6) (heap 1 0) ∧
    ¬ Aligned (tail true) ((tail false).ren Ren.swap) (((), 9), 6) (heap 0 1) :=
  Proofs.neither

/-- With zero in both cells, only the constant program can return 1. -/
theorem reject (φ : Fx) : ¬ H (.eqLab exits (term true) (term false) (record 0 0 φ)) :=
  Proofs.reject φ

end SSA.SchedulerRecords.Exchange.Cells
