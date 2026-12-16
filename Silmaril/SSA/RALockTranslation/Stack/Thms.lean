module

public import Silmaril.SSA.RALockTranslation.Stack.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Stack

/-! Finite nested critical sections for Neel Krishnaswami's local
heap and RA thread machines, §§8.7, 9.4(d), 11.4. See
NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (heapSig A).R X} {s t : Finset A} (g : Registry A L El)

/-- Characterize a whole nested §8.7 triple by one separated heap
contract. No restriction on the ordinary heap operations. -/
theorem stack_iff (is : List L) (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q) :
    (heapThreads A).Triple (sourceStack g c is) P Q ↔
      (heapMachine A).Triple c (lent g is P) (restored g is Q) :=
  Proofs.stack_iff g is hs ht

/-- Compile a whole nested source triple, retaining the caller's
original key. Exact private ownership excludes free. -/
theorem stack_exact (is : List L) (τ : A) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (ha : Acts (fun a : (heapSig A).Act => a.kind ≠ .free) c)
    (tr : (heapThreads A).Triple (sourceStack g c is) P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (stack g c is τ) (pre τ P) (post τ Q) :=
  Proofs.stack_exact g is τ hs ht ha tr

/-- Arbitrary heap operations under finitely many nested locks.
Only the private heap acquires retired histories. -/
theorem stack_retired (is : List L) (τ : A) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (tr : (heapThreads A).Triple (sourceStack g c is) P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (stack g c is τ)
      (pre τ (star P (zeros A))) (post τ (starPost Q (zeros A))) :=
  Proofs.stack_retired g is τ hs ht tr

/-- The fresh outer key and result fit the sequence, loop and parallel rules. -/
theorem enter_exact (i : L) (is : List L) (τ : A) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (ha : Acts (fun a : (heapSig A).Act => a.kind ≠ .free) c)
    (tr : (heapThreads A).Triple (sourceStack g c (i :: is)) P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (enterStack g c i is τ) (pre τ P) (result Q) :=
  Proofs.enter_exact g i is τ hs ht ha tr

/-- The same outer interface for the translation allowing free. -/
theorem enter_retired (i : L) (is : List L) (τ : A) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (tr : (heapThreads A).Triple (sourceStack g c (i :: is)) P Q) :
    (raLockM A (Val A) El).Thread (Registered g) (enterStack g c i is τ)
      (pre τ (star P (zeros A))) (result (starPost Q (zeros A))) :=
  Proofs.enter_retired g i is τ hs ht tr

end SSA.RALockTranslation
