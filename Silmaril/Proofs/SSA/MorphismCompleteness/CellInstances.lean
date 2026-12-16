module

public import Silmaril.SSA.MorphismCompleteness.CellModels
import Silmaril.Proofs.SSA.MorphismCompleteness.CellLocality

/-!
# Two interpretations of the same sequential heap theory

Neel Krishnaswami's standard model and Silmaril's reserved-cell
countermodel. See `NOTICES/KrishnaswamiSSA`.
-/

public section
noncomputable section

namespace Silmaril.SSA.MorphismCompleteness.CellRules.Proofs

open _root_.SSA Nom Ref Std HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N]

/-- The generalized contracts specialize without changing the port. -/
theorem standard_contracts :
    contracts (standard N) (Allocation.standardCells N) = specs N := by
  have h : spec (standard N) (Allocation.standardCells N) = (specs N).sp := by
    funext f
    cases f <;> rfl
  unfold contracts
  rw [h]
  rfl

theorem reserved_contracts :
    contracts (Reserved.implementation N) (reserved N) = Reserved.specs N := by
  have h : spec (Reserved.implementation N) (reserved N) = (Reserved.specs N).sp := by
    funext f
    cases f <;> rfl
  unfold contracts
  rw [h]
  rfl

/-- Standard membership, using the previously validated table. -/
theorem standard_lawful : Lawful (standard N) (Allocation.standardCells N) := by
  refine {
    equivariant := Std.equivariant
    enabled := fun a w h => (step_nonempty a h).ne_empty rfl
    specified := ?_
    equations := ?_
    precise := fun l γ => ptAnyF_determinate ((model N).val l γ)
    functional := ?_
    fit := ResourceLaws.standard_fit
    noPrivate := ReservedHeap.Proofs.standardNoPrivate
    readOnly := Std.readOnly_read
    deterministic := ?_
    allocFresh := ?_
    noInvent := Std.noInvent
    localActions := ?_ }
  · intro f
    change ((contracts _ _).sp f).Valid _
    rw [standard_contracts]
    exact Std.specs_valid f
  · rw [standard_contracts]
    exact fun e h h' => RuleCorrespondence.heap_valid (standard_iff.mp e) h h'
  · intro Γ l γ
    change ((pt (𝔸 := N) (l.wk (B := (.base SBase.val : sig.Ty))) (.var .z)).fam γ).Functional
    rw [fam_pt_val]
    exact ptValF_functional _
  · intro f h
    cases f with
    | read => exact deterministic_read
    | write => exact deterministic_write
    | alloc => exact deterministic_alloc
    | free => exact deterministic_free
    | ch => exact (h rfl).elim
  · intro v w O h o ho
    change (mach N).step ⟨SEOp.alloc, v⟩ w = _ at h
    rw [Std.step_alloc] at h
    rw [← Option.some.inj h] at ho
    obtain ⟨l, hw, hv, e⟩ := ho
    exact ⟨l, _, hw, hv, e⟩
  · rw [standard_contracts]
    exact LocalOutcomes.standard_i9 Std.specs_valid

/-- All hypotheses hold simultaneously without altering any pure value or instruction. -/
theorem reserved_lawful : Lawful (Reserved.implementation N) (reserved N) := by
  refine {
    equivariant := Reserved.equivariant
    enabled := Reserved.enabled
    specified := ?_
    equations := ?_
    precise := ReservedHeap.precise
    functional := ReservedHeap.functional
    fit := ReservedHeap.fit
    noPrivate := ReservedHeap.noPrivate
    readOnly := Reserved.readOnly
    deterministic := Reserved.deterministic
    allocFresh := ?_
    noInvent := Reserved.noInvent
    localActions := ?_ }
  · intro f
    change ((contracts _ _).sp f).Valid _
    rw [reserved_contracts]
    exact Reserved.spec_valid f
  · rw [reserved_contracts]
    exact fun e h h' => ReservedHeap.valid e h h'
  · intro v w O h o ho
    change (mach N).step ⟨SEOp.alloc, Reserved.encode v⟩ w = _ at h
    rw [Std.step_alloc, ReservedHeap.support] at h
    rw [← Option.some.inj h] at ho
    obtain ⟨l, hw, hv, e⟩ := ho
    exact ⟨l, _, hw, hv, e⟩
  · rw [reserved_contracts]
    exact ReservedHeap.locality

end Silmaril.SSA.MorphismCompleteness.CellRules.Proofs
