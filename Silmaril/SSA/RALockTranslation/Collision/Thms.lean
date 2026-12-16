module

public import Silmaril.SSA.RALockTranslation.Collision.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Collision

/-! A fresh allocation can collide with a pointer received later.
A new counterexample on Neel Krishnaswami's heap thread machines,
parallel §§8.7–8. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

omit [Infinite A] in
theorem supports_privateFresh : Supports (↑(∅ : Finset A) : Set A) (privateFresh A) :=
  Proofs.supports_privateFresh

/-- The code needs only the protected address. -/
theorem supports_allocateThenTake (x : A) :
    Supports (↑({x} : Finset A) : Set A) (allocateThenTake x) :=
  Proofs.supports_allocateThenTake x

/-- Even with *every* initial known set, the fresh private address
cannot appear as a hidden pointer in the subsequent take. -/
theorem allocation_known (x : A) :
    (tracked A).Triple (allocateThenTake x) (kn {Heap.empty}) (knPost (privateFresh A)) :=
  Proofs.allocation_known x

omit [Infinite A] in
theorem plain_allocateThenTake (x : A) :
    plain (allocateThenTake x) = (embed A (Heap A) One (allocateOne A)).bind
      fun _ => heapSection (heapFamily (cellInv x)) (headRead x) :=
  Proofs.plain_allocateThenTake x

/-- The two blocks are balanced and need no free actions. -/
theorem allocation_plan (l τ x : A) (retire : Bool) :
    Plan (cellRegistry l x) τ retire ∅ (fun _ => ∅) (plain (allocateThenTake x))
      (reservedAllocateThenTake l τ x) :=
  Proofs.allocation_plan l τ x retire

/-- A single fixed domain and a singleton support bound on the
invariant leave its stored names unbounded. -/
theorem cell_hidden (x : A) (D : Finset A) :
    ∃ k ∈ guard (cellInv x), ¬ supp k ⊆ D ∪ supp (heapFamily (cellInv x)) :=
  Proofs.cell_hidden x D

/-- The §8.7 triple fails even though the post is invariant under
all renamings. The one-cell guard can return the allocated address. -/
theorem allocation_plain (x : A) :
    ¬ (heapThreads A).Triple (plain (allocateThenTake x)) {Heap.empty} (privateFresh A) :=
  Proofs.allocation_plain x

end SSA.RALockTranslation
