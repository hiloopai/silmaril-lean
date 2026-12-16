module

public import Silmaril.SSA.RALockTranslation.Pointers.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Pointers

/-! Repeated acquisition of Neel Krishnaswami's two-cell hidden-pointer lock.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine LockNames Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

/-- The original local lock can lend a name absent from its own support. -/
theorem pointer_source (x : A) :
    (heapThreads A).Triple (heapSection (listFam x) (headRead x)) {Heap.empty} (pointerPost x) :=
  Proofs.pointer_source x

/-- Both acquisitions work with the moving private key. No inequality
between the two replies may be inferred from the hidden name. -/
theorem pointer_twice (l τ x : A) :
    (raLockM A (Val A) One).Thread (TAct One (raW A (Val A)))
      (readTwice l τ x) (pre τ {Heap.empty}) (result (pointerPost x)) :=
  Proofs.pointer_twice l τ x

/-- The guarded resources can be initialized for each possible hidden pointer. -/
theorem pointer_realizable (l x a : A) (hl : l ≠ x) (ha : l ≠ a) (hx : a ≠ x) :
    ∃ w ∈ (resource l (listFam x)).sat (), w ∈ scA l (cell2 x a).val :=
  Proofs.pointer_realizable l x a hl ha hx

end SSA.RALockTranslation
