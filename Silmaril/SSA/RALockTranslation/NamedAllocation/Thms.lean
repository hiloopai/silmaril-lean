module

public import Silmaril.SSA.RALockTranslation.NamedRead.Thms
import Silmaril.Proofs.SSA.RALockTranslation.NamedAllocation

/-! Completion and replies of allocation followed by a guarded
read on Neel Krishnaswami's named RA machine. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A] {l τ x b : A}
  {H : Hist A (Val A)} {U T V : View A} {t : ℕ} {v : Val A}
  {F : Finset Unit} {B : Finset A} {w z : WStore A (Val A)} {y : WStore A (Val A) × Free Unit}

/-- Prepending the private allocation preserves exactly the
readable payloads of the named critical section. All binders
can avoid any specified finite set. -/
theorem named_allocation_iff (ne : τ ≠ l) (hu : w.val.val τ = some (.view U))
    (ht : w.val.val l = some (.view T)) (hx : w.val.val x = some (.hist H)) (D : Finset A) :
    (∃ B y, Disjoint B D ∧ (lockMachine (cellRegistry l x).locks).Exits
      (reservedAllocateThenTake l τ x) (w, Free.some F) B v y) ↔
    () ∈ F ∧ ∃ t V, (U ⊔ T).ts x ≤ t ∧ H.msg t = some (v, V) :=
  Proofs.named_allocation_iff ne hu ht hx D

/-- A well-formed store supplies a message at the merged
timestamp. Under the cell and view premises, existence of a
complete run is equivalent to the free bit being set. -/
theorem named_allocation_completes (ne : τ ≠ l) (hu : w.val.val τ = some (.view U))
    (ht : w.val.val l = some (.view T)) (hx : w.val.val x = some (.hist H)) (D : Finset A) :
    (∃ v B y, Disjoint B D ∧ (lockMachine (cellRegistry l x).locks).Exits
      (reservedAllocateThenTake l τ x) (w, Free.some F) B v y) ↔ () ∈ F :=
  Proofs.named_allocation_completes ne hu ht hx D

end SSA.RALockTranslation
