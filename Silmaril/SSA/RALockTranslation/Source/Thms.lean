module

public import Silmaril.SSA.RALockTranslation.Source.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Source

/-! Elimination of a whole local heap critical section in Neel Krishnaswami's
unrestricted take model (§8.7). See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {F : Fam A Unit (Heap A)} {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (heapSig A).R X} {s t : Finset A}

omit [Infinite A] in
theorem heapFamily_determinate (I : HInv A (Val A)) : (heapFamily I).Determinate :=
  Proofs.heapFamily_determinate I

/-- Extract the body triple from the original semantic section triple,
including heaps with names hidden from the guard's support. Free is allowed. -/
theorem section_elim (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (h : (heapThreads A).Triple (heapSection F c) P Q) :
    (heapMachine A).Triple c (star P (F.sat ())) (starPost Q (F.sat ())) :=
  Proofs.section_elim hf hs ht h

/-- In §8.7 the body rule characterizes the whole semantic triple.
No finite support of the private precondition is required. -/
theorem section_iff (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) :
    (heapThreads A).Triple (heapSection F c) P Q ↔
      (heapMachine A).Triple c (star P (F.sat ())) (starPost Q (F.sat ())) :=
  Proofs.section_iff hf hs ht

/-- Carry a whole heap-thread triple, including a precise variable-footprint
lock, into the RA thread machine. -/
theorem translate (l τ : A) (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (ha : Acts (fun a : (heapSig A).Act => a.kind ≠ .free) c)
    (h : (heapThreads A).Triple (heapSection F c) P Q) :
    (raLockM A (Val A) One).Thread (TAct One (raW A (Val A)))
      (locked (El := One) (i := ()) (resource l F) l c τ) (pre τ P) (result Q) :=
  Proofs.translate l τ hf hs ht ha h

/-- Translate a local heap-section triple at any registered lock.
The result can be used directly with sequence, iteration and parallel. -/
theorem translate_registered {Srt L : Type} {El : Srt → Type} [∀ i, Nominal A (El i)]
    (g : Registry A L El) (i : L) (τ : A) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (ha : Acts (fun a : (heapSig A).Act => a.kind ≠ .free) c)
    (h : (heapThreads A).Triple (heapSection (heapFamily (g.inv i)) c) P Q) :
    (raLockM A (Val A) El).Thread (Registered g)
      (locked (g.family i) (g.key i) c τ) (pre τ P) (result Q) :=
  Proofs.translate_registered g i τ hs ht ha h

end SSA.RALockTranslation
