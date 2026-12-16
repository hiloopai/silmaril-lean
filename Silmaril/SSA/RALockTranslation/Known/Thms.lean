module

public import Silmaril.SSA.RALockTranslation.Tracked.Thms
import Silmaril.Proofs.SSA.RALockTranslation.Known

/-! Comparing Neel Krishnaswami's two local readings of a critical
section (§§8.7–8). See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {F : Fam A Unit (Heap A)} {P : Set (Heap A)} {Q : Set (X × Heap A)}
  {c : Tree (heapSig A).R X} {s t D K : Finset A}

/-- Lift a triple for a whole heap tree to the §8.8 machine. -/
theorem tracked_body (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q)
    (tr : (heapMachine A).Triple c P Q) :
    (tracked A).Triple (trackedBody c) (kn P) (knPost Q) :=
  Proofs.tracked_body hs ht tr

/-- Exact body contract for one private heap and initial known set.
Only the incoming resource is restricted. Release may loan out any
heap satisfying the original guard. -/
theorem tracked_at_iff (p : Heap A) (K : Finset A) (hf : F.Determinate)
    (hs : Supports (↑s : Set A) c) (ht : Supports (↑t : Set A) Q) :
    (tracked A).Triple (trackedSection F c) {(p, Kn.some K)} (knPost Q) ↔
      (heapMachine A).Triple c (star {p} (incoming F (supp p ∪ s ∪ t) K))
        (starPost Q (F.sat ())) :=
  Proofs.tracked_at_iff p K hf hs ht

/-- Checking all initial knowledge sets is exact for a bracketed
section with an ordinary heap body and a knowledge-independent post. -/
theorem tracked_iff (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) :
    (tracked A).Triple (trackedSection F c) (kn P) (knPost Q) ↔
      (heapMachine A).Triple c (star P (F.sat ())) (starPost Q (F.sat ())) :=
  Proofs.tracked_iff hf hs ht

/-- For each private heap it suffices to check one specific K.
This does not require knowing all the names the lock could lend. -/
theorem tracked_one_iff (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) :
    (∀ p ∈ P, (tracked A).Triple (trackedSection F c)
      {(p, Kn.some ((supp p ∪ s ∪ t) \ supp F))} (knPost Q)) ↔
      (tracked A).Triple (trackedSection F c) (kn P) (knPost Q) :=
  Proofs.tracked_one_iff hf hs ht

/-- Equivalence of the §8.7 and §8.8 section triples. The local
machines may have different individual outcomes. -/
theorem readings_iff (hf : F.Determinate) (hs : Supports (↑s : Set A) c)
    (ht : Supports (↑t : Set A) Q) :
    (tracked A).Triple (trackedSection F c) (kn P) (knPost Q) ↔
      (heapThreads A).Triple (heapSection F c) P Q :=
  Proofs.readings_iff hf hs ht

end SSA.RALockTranslation
