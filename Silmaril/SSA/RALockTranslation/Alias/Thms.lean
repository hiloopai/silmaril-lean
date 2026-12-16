module

public import Silmaril.SSA.RALockTranslation.Alias.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Alias

/-! How initial knowledge affects Neel Krishnaswami's hidden-pointer
example (§8.8). See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine LockNames Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A : Type} [DecidableEq A] [Infinite A]

omit [Infinite A] in
theorem supports_exceptName (b : A) : Supports (↑({b} : Finset A) : Set A) (exceptName b) :=
  Proofs.supports_exceptName b

omit [Infinite A] in
theorem supports_headRead (x : A) : Supports (↑({x} : Finset A) : Set A) (headRead x) :=
  Proofs.supports_headRead x

/-- For a particular initial K, the triple excluding b holds *exactly*
when b is unknown. An incoming b would have to bind and can be
renamed away from the post. The whole heap remains with the lock. -/
theorem pointer_known (x b : A) (hb : b ≠ x) (K : Finset A) :
    (tracked A).Triple (trackedSection (listFam x) (headRead x))
      {(Heap.empty, Kn.some K)} (knPost (exceptName b)) ↔ b ∉ K :=
  Proofs.pointer_known x b hb K

/-- The fixed empty known set can validate a triple that fails for
the unrestricted take. -/
theorem empty_known_insufficient (x b : A) (hb : b ≠ x) :
    (tracked A).Triple (trackedSection (listFam x) (headRead x))
      {(Heap.empty, Kn.some ∅)} (knPost (exceptName b)) ∧
    ¬ (heapThreads A).Triple (heapSection (listFam x) (headRead x)) {Heap.empty} (exceptName b) :=
  Proofs.empty_known_insufficient x b hb

end SSA.RALockTranslation
