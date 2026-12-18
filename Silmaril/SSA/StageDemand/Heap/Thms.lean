module

public import Silmaril.SSA.StageDemand.Heap.Defs
import Silmaril.Proofs.SSA.StageDemand.Heap

/-! A counterexample to deriving Silmaril's public batch premise by body
refinement alone. Independent of Neel Krishnaswami's guarded forward claims.
See `docs/ssa/ssa-v2/comparisons/stage-demand.md`. -/

public section
namespace SSA.Pool.StageDemand.Example

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open scoped ProdAlg Pointwise
noncomputable section
attribute [local instance] partAlg

/-- The start and model hypotheses of the loop theorem. The map also preserves names. -/
theorem assumptions : BackHyp M Std.Fml.sem E (id : Y → Y) Heap.dom D ∧
    UnifHypR M Std.Fml.sem J J ∅ body body id ∧ KeepsNames ∅ J₀ (id : ℕ → ℕ) ∧
    Supports (↑D : Set ℕ) J₀ ∧ Supports (↑D : Set ℕ) (0 : ℕ) ∧ (0, emp) ∈ J D ∧
    Start E D Tbl.nil 0 emp none (.num 0) ∧ Fits Std.Fml.sem (pool body) (E.part (.num 0)) :=
  Proofs.assumptions

/-- The mapped and public bodies refine one another at every part. -/
theorem body_equiv (K : Finset ℕ) (a : ℕ) (p : R) :
    EquivRet M Std.Fml.sem K (Tree.bind (body a) (Tree.rmap id)) (body (id a)) p :=
  Proofs.body_equiv K a p

/-- The common loop returns. Collecting the result marks and enables marked quiet moves forever. -/
theorem external_inf : Infs M Std.Fml.sem E D (pool body) (.num 0) :=
  Proofs.external_inf

/-- The waiting state has validity, the split relation, original marks and the public join. -/
theorem boundary : StageReader.Next M Std.Fml.sem E Heap.dom J₀ J ∅ D body body id D
    Tbl.nil 0 0 emp none waiting 1 (D, pool body, .num 0) (pool body) :=
  Proofs.boundary

/-- Every positive width works beside the original resuming observer. -/
theorem original_inf (n : ℕ) (pos : 0 < n) : Original body n :=
  Proofs.original_inf n pos

/-- The liberal observer can neither leave its initial state nor mark before collection. -/
theorem waits : WaitsForResult liberal (fun _ => False) {waiting} :=
  Proofs.waits

/-- No width works beside the public lazy observer, including zero. -/
theorem public_not_inf (n : ℕ) : ¬ Public n :=
  Proofs.public_not_inf n

/-- The initial boundary already refutes the universal batch premise. -/
theorem not_batchProgress :
    ¬ StageReader.BatchProgress M Std.Fml.sem E Heap.dom J₀ J ∅ D body body id D 0 (D, pool body, .num 0) :=
  Proofs.not_batchProgress

/-- Even on this fixed heap and observer, there is no rule giving
`BatchProgress` from the other loop hypotheses, body equivalence,
name preservation, initial `Next` and all positive original batches.
This universal implication is Silmaril's test of a possible strengthening. -/
theorem not_progress_of_equiv :
    ¬ (∀ c : Body, BackHyp M Std.Fml.sem E (id : Y → Y) Heap.dom D →
      UnifHypR M Std.Fml.sem J J ∅ c c id → KeepsNames ∅ J₀ (id : ℕ → ℕ) →
      Supports (↑D : Set ℕ) J₀ → Supports (↑D : Set ℕ) (0 : ℕ) → (0, emp) ∈ J D →
      Start E D Tbl.nil 0 emp none (.num 0) → Fits Std.Fml.sem (pool c) (E.part (.num 0)) →
      (∀ K a p, EquivRet M Std.Fml.sem K (Tree.bind (c a) (Tree.rmap id)) (c (id a)) p) →
      Infs M Std.Fml.sem E D (pool c) (.num 0) →
      StageReader.Next M Std.Fml.sem E Heap.dom J₀ J ∅ D c c id D
        Tbl.nil 0 0 emp none waiting 1 (D, pool c, .num 0) (pool c) →
      (∀ n, 0 < n → Original c n) →
      StageReader.BatchProgress M Std.Fml.sem E Heap.dom J₀ J ∅ D c c id D 0 (D, pool c, .num 0)) := by
  obtain ⟨bk, unif, names, inv, zero, mem, start, fit⟩ := assumptions
  exact fun rule => not_batchProgress
    (rule body bk unif names inv zero mem start fit body_equiv external_inf boundary original_inf)

end
end SSA.Pool.StageDemand.Example
