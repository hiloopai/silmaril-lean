module

public import Silmaril.SSA.FootprintCompleteness.Thms
public import Silmaril.SSA.FootprintCompleteness.Examples.Defs
import Silmaril.Proofs.SSA.FootprintCompleteness.Examples

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FootprintCompleteness

open Nom SepAlg Ref SSA.Std HeapTypicality VectorTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
open Silmaril.SSA.AssertionCompleteness (realize)
open Example

/-- Every environment admits an input, and no environment admits the empty heap. -/
theorem sized_inputs (γ : (model N).env inputs) :
    ((sized (N := N)).sat γ).Nonempty ∧ emp ∉ sized.sat γ :=
  Proofs.sized_inputs γ

/-- An exact cardinality precondition has no bounded admissible basis. -/
theorem no_basis (k : ℕ) : ¬ Based k (sized (N := N)) :=
  Proofs.no_basis k

/-- No single ghost of any pinned data type can name these inputs. -/
theorem not_named : ¬ Named (sized (N := N)) :=
  Proofs.not_named

/-- Move a heap action across a two-way branch on unbounded inputs.
The post records the selected tag, the returned cell and the exact
size of the remaining heap. This uses the pinned equation table. -/
theorem allocate_case :
    Der (specs N) (effects N) (.eqReg (boundary.star sized)
      (route exits (realize (model N) before)) (route exits (realize (model N) after)) sized) :=
  Proofs.allocate_case

/-- Both programs have an exit at every input. Membership in the boundary
forces the indicated tag and the singleton at the returned address. -/
theorem allocate_runs (γ : (model N).env inputs) (w : Heap N) :
    ∃ B a v u, (model N).M.Exits ((route exits (realize (model N) before)).den γ) w B a v ∧
      (model N).M.Exits ((route exits (realize (model N) after)).den γ) w B a v ∧
      Disjoint B (supp w ∪ supp γ) ∧ Join u w v ∧ u ∈ boundary.at γ a :=
  Proofs.allocate_runs γ w

/-- Dropping the tag would identify these two jumps. Their payloads
and heaps are identical, but even the empty frame separates them. -/
theorem tag_observable {A : sig.Ty} (v : Tm sig .pure Γ A) {P : Assn (model N) Γ}
    {γ : (model N).env Γ} {w : Heap N} (hw : w ∈ P.sat γ) :
    ¬ AgreeReg (l := .prod (.arr A) (.arr A)) (.app (.fst .stoup) v) (.app (.snd .stoup) v) P :=
  Proofs.tag_observable v hw

/-- Every environment admits a heap, and the left flag admits even
the empty heap. Adding a disjoint frame preserves this precondition. -/
theorem threshold_inputs (k : ℕ) :
    Upward (threshold (N := N) k) ∧ (∀ γ, ((threshold (N := N) k).sat γ).Nonempty) ∧
      emp ∈ (threshold (N := N) k).sat ((.unit, .num 0), .inl .unit) :=
  Proofs.threshold_inputs k

/-- No heap-size cutoff determined by the programs and exit interface
alone suffices. The first failing size for this fixed pair is exactly
`k + 1`, however large `k` is. -/
theorem cutoff_iff (k j : ℕ) :
    Der (specs N) (effects N) (.eqReg units
      (route unitExits (realize (model N) alwaysLeft)) (route unitExits (realize (model N) byFlag))
      (small j (threshold k))) ↔ j ≤ k :=
  Proofs.cutoff_iff k j

/-- The full equation fails already in the standard model, so no
sound equation table can derive it. -/
theorem cutoff_invalid (k : ℕ) :
    ¬ EqReg units (route unitExits (realize (model N) alwaysLeft))
      (route unitExits (realize (model N) byFlag)) (threshold k) :=
  Proofs.cutoff_invalid k

end SSA.FootprintCompleteness
