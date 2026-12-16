module

public import Silmaril.SSA.RALockTranslation.Block.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Block

/-! Composite lock transfers with independent entry and exit lists.
The heap side uses Neel Krishnaswami's unrestricted take and exhale.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (heapSig A).R X} {s t u : Finset A} (g : Registry A L El)

/-- Finite lists of supported guards require no global registry bound. -/
theorem supports_restored (js : List L) (ht : Supports (↑t : Set A) Q) :
    ∃ r : Finset A, Supports (↑r : Set A) (restored g js Q) :=
  Proofs.supports_restored g js ht

/-- The full block remains a supported admissible heap thread. -/
theorem sourceBlock_code (is js : List L) (hs : Supports (↑s : Set A) c) :
    Acts (TAct One (heapMachine A)) (sourceBlock g is js c) ∧
      ∃ v : Finset A, Supports (↑v : Set A) (sourceBlock g is js c) :=
  Proofs.sourceBlock_code g is js hs

/-- Entry and exit lists can differ even as multisets. No reservation,
support of the precondition or lock-order hypothesis on the heap side. -/
theorem block_iff (is js : List L) (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q) :
    (heapThreads A).Triple (sourceBlock g is js c) P Q ↔
      (heapMachine A).Triple c (lent g is P) (restored g js Q) :=
  Proofs.block_iff g is js hs ht

/-- Compose around an arbitrary registered, key-preserving body.
The incoming and acquired reservations must be the outgoing and
released ones, with no overlap within either union. -/
theorem block_thread [DecidableEq L] (τ : A) (is js : List L) (K H : Finset L)
    (ni : is.Nodup) (nj : js.Nodup) (di : Disjoint is.toFinset K) (dj : Disjoint js.toFinset H)
    (balance : is.toFinset ∪ K = js.toFinset ∪ H)
    (hp : Supports (↑u : Set A) P) (ht : Supports (↑t : Set A) Q)
    {b : Tree (raLockSig A (Val A) El).R X}
    (hb : (raLockM A (Val A) El).Thread (Registered g) b (pre τ (lent g is P)) (post τ (restored g js Q))) :
    (raLockM A (Val A) El).Thread (Registered g) (borrowAll g τ (returnAll g τ b js) is)
      (holding g τ P K) (heldPost g τ Q H) :=
  Proofs.block_thread g τ is js K H ni nj di dj balance hp ht hb

/-- Transport a whole §8.7 block with independent lock lists, preserving
the caller's key and exactly the live heap. -/
theorem block_exact [DecidableEq L] (τ : A) (is js : List L) (K H : Finset L)
    (ni : is.Nodup) (nj : js.Nodup) (di : Disjoint is.toFinset K) (dj : Disjoint js.toFinset H)
    (balance : is.toFinset ∪ K = js.toFinset ∪ H)
    (hs : Supports (↑s : Set A) c) (hp : Supports (↑u : Set A) P) (ht : Supports (↑t : Set A) Q)
    (ha : Acts (fun a : (heapSig A).Act => a.kind ≠ .free) c)
    (tr : (heapThreads A).Triple (sourceBlock g is js c) P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (reservedBlock g τ is js c)
      (holding g τ P K) (heldPost g τ Q H) :=
  Proofs.block_exact g τ is js K H ni nj di dj balance hs hp ht ha tr

/-- Free is allowed when all retired histories accompany the caller.
Every returned lock still satisfies its exact registered invariant. -/
theorem block_retired [DecidableEq L] (τ : A) (is js : List L) (K H : Finset L)
    (ni : is.Nodup) (nj : js.Nodup) (di : Disjoint is.toFinset K) (dj : Disjoint js.toFinset H)
    (balance : is.toFinset ∪ K = js.toFinset ∪ H)
    (hs : Supports (↑s : Set A) c) (hp : Supports (↑u : Set A) P) (ht : Supports (↑t : Set A) Q)
    (tr : (heapThreads A).Triple (sourceBlock g is js c) P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (reservedBlock g τ is js c)
      (holding g τ (star P (zeros A)) K) (heldPost g τ (starPost Q (zeros A)) H) :=
  Proofs.block_retired g τ is js K H ni nj di dj balance hs hp ht tr

end SSA.RALockTranslation
