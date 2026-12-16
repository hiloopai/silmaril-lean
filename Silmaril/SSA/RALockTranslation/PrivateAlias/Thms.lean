module

public import Silmaril.SSA.RALockTranslation.ReservedRead.Thms
public import Silmaril.SSA.RALockTranslation.Collision.Thms
import Silmaril.Proofs.SSA.RALockTranslation.PrivateAlias

/-! Allocation before a loan on Neel Krishnaswami's RA resource
machine. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A] {l τ x b : A}

omit [Infinite A] in
/-- The first block compiles to one RA allocation. -/
theorem allocate_body (τ : A) :
    body One τ (allocateOne A) = memOp One (⟨.alloc, (τ, .num 1)⟩ : (raSig A (Val A)).Act) :=
  Proofs.allocate_body τ

/-- Actual exit of the RA plan with the allocated name as reply.
All binders can avoid an arbitrary finite set, so renaming cannot
repair the alias. The input has just one zero view. -/
theorem allocation_alias_exit (ht : τ ≠ x) (hl : l ≠ x) (htl : τ ≠ l) (D : Finset A) :
    ∃ b n m z, b ≠ n ∧ b ≠ m ∧ n ≠ m ∧ Disjoint {b, n, m} D ∧
      z ∈ scA τ (Heap.single b (.num 1)).val ∧
      (raLockM A (Val A) One).Exits (reservedAllocateThenTake l τ x)
        ⟨initial {τ} Heap.empty, initial_wf _ _⟩ {b, n, m} (.name b) z :=
  Proofs.allocation_alias_exit ht hl htl D

/-- For both exact and retiring posts, the all-K triple does
not transfer to the balanced RA plan. -/
theorem allocation_ra (ht : τ ≠ x) (hl : l ≠ x) (htl : τ ≠ l) (retire : Bool) :
    ¬ (raLockM A (Val A) One).Triple (reservedAllocateThenTake l τ x)
      (carry (cellRegistry l x) τ retire {Heap.empty} ∅)
      (carried (cellRegistry l x) τ retire (privateFresh A) (fun _ => ∅)) :=
  Proofs.allocation_ra ht hl htl retire

end SSA.RALockTranslation
