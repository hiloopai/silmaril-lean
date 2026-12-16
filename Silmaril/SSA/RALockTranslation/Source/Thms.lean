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

omit [Nominal A X] in
/-- Embedded heap trees respect the local action discipline. -/
theorem heap_acts (c : Tree (heapSig A).R X) :
    Acts (TAct One (heapMachine A)) (embed A (Heap A) One c) :=
  Proofs.heap_acts c

omit [Nominal A X] in
theorem takeBefore_acts (F : Fam A Unit (Heap A)) {b : Tree (sourceSig A).R X}
    (ha : Acts (TAct One (heapMachine A)) b) :
    Acts (TAct One (heapMachine A)) (takeBefore F b) :=
  Proofs.takeBefore_acts F ha

omit [Nominal A X] in
theorem release_acts {b : Tree (sourceSig A).R X} (hf : F.Determinate)
    (ha : Acts (TAct One (heapMachine A)) b) :
    Acts (TAct One (heapMachine A)) (b.bind (release F)) :=
  Proofs.release_acts hf ha

omit [Nominal A X] in
/-- Take and determinate exhale preserve the thread action discipline. -/
theorem bracket_acts {b : Tree (sourceSig A).R X} (hf : F.Determinate)
    (h : Acts (TAct One (heapMachine A)) b) :
    Acts (TAct One (heapMachine A)) (bracket F b) :=
  Proofs.bracket_acts hf h

theorem supports_takeBefore (F : Fam A Unit (Heap A)) {b : Tree (sourceSig A).R X}
    (hs : Supports (↑s : Set A) b) : Supports (↑(supp F ∪ s) : Set A) (takeBefore F b) :=
  Proofs.supports_takeBefore F hs

theorem supports_release (F : Fam A Unit (Heap A)) {b : Tree (sourceSig A).R X}
    (hs : Supports (↑s : Set A) b) : Supports (↑(supp F ∪ s) : Set A) (b.bind (release F)) :=
  Proofs.supports_release F hs

/-- Wrapping a thread adds at most the support of its guard. -/
theorem supports_bracket {b : Tree (sourceSig A).R X} (hs : Supports (↑s : Set A) b) :
    Supports (↑(supp F ∪ s) : Set A) (bracket F b) :=
  Proofs.supports_bracket hs

/-- Ordinary code has the same triples in the heap and local thread machines. -/
theorem heap_embed_iff (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q) :
    (heapThreads A).Triple (embed A (Heap A) One c) P Q ↔ (heapMachine A).Triple c P Q :=
  Proofs.heap_embed_iff hs ht

/-- A §8.7 acquisition supplies any fitting guard heap to the body. -/
theorem takeBefore_iff (F : Fam A Unit (Heap A)) {b : Tree (sourceSig A).R X}
    (ha : Acts (TAct One (heapMachine A)) b) (hs : Supports (↑s : Set A) b)
    (ht : Supports (↑t : Set A) Q) :
    (heapThreads A).Triple (takeBefore F b) P Q ↔ (heapThreads A).Triple b (star P (F.sat ())) Q :=
  Proofs.takeBefore_iff F ha hs ht

/-- An independent §8.7 exhale demands the actual guarded part on
each return from the body. The reply of the body is preserved. -/
theorem release_iff {b : Tree (sourceSig A).R X} (hf : F.Determinate)
    (ha : Acts (TAct One (heapMachine A)) b) (hs : Supports (↑s : Set A) b)
    (ht : Supports (↑t : Set A) Q) :
    (heapThreads A).Triple (b.bind (release F)) P Q ↔
      (heapThreads A).Triple b P (starPost Q (F.sat ())) :=
  Proofs.release_iff hf ha hs ht

/-- Eliminate or introduce one critical section with a thread body.
Acquisition ranges over all compatible guard heaps. -/
theorem bracket_iff {b : Tree (sourceSig A).R X} (hf : F.Determinate)
    (ha : Acts (TAct One (heapMachine A)) b) (hs : Supports (↑s : Set A) b)
    (ht : Supports (↑t : Set A) Q) :
    (heapThreads A).Triple (bracket F b) P Q ↔
      (heapThreads A).Triple b (star P (F.sat ())) (starPost Q (F.sat ())) :=
  Proofs.bracket_iff hf ha hs ht

/-- In §8.7 the body rule characterizes the whole semantic triple.
No finite support of the private precondition is required. -/
theorem section_iff (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) :
    (heapThreads A).Triple (heapSection F c) P Q ↔
      (heapMachine A).Triple c (star P (F.sat ())) (starPost Q (F.sat ())) :=
  Proofs.section_iff hf hs ht

/-- Extract the body triple from the original semantic section triple,
including heaps with names hidden from the guard's support. Free is allowed. -/
theorem section_elim (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) (h : (heapThreads A).Triple (heapSection F c) P Q) :
    (heapMachine A).Triple c (star P (F.sat ())) (starPost Q (F.sat ())) :=
  Proofs.section_elim hf hs ht h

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
