module

public import Silmaril.SSA.RetainedNames.TwoReads.Defs
import Silmaril.Proofs.SSA.RetainedNames.TwoReads

/-! # Checking Neel Krishnaswami's hidden-pointer example in the §8.8 reading -/

public section

namespace Silmaril.SSA.RetainedNames.TwoReads

open _root_.SSA Nom SepAlg Machine GhostHeap LockNames

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- The assertion mentions exactly the root, even though its heap also contains a pointer. -/
theorem list_support (l : 𝔸) : supp (𝔸 := 𝔸) (listFam l) = {l} :=
  Proofs.list_support l

omit [Infinite 𝔸] in
/-- Initially the tree only needs the root. -/
theorem thread_support (l : 𝔸) : Supports (↑({l} : Finset 𝔸) : Set 𝔸) (thread l) :=
  Proofs.thread_support l

/-- On this run the first release leaves the thread with the empty heap and an enlarged K. -/
theorem after_release {l a : 𝔸} (ha : a ≠ l) (K : Finset 𝔸) :
    (reading 𝔸).ReachesD ∅ (thread l) (emp, Kn.some K)
      (supp (cell2 l a) \ (K ∪ {l})) (rest l a) (emp, Kn.some (K ∪ supp (cell2 l a))) :=
  Proofs.after_release ha K

/-- Every finite support of the remaining tree contains the pointer read before release. -/
theorem retained {l a : 𝔸} (ha : a ≠ l) {D : Finset 𝔸}
    (hd : Supports (↑D : Set 𝔸) (rest l a)) : a ∈ D :=
  Proofs.retained ha hd

/-- Even starting with no names known, the same pointer can now come back. -/
theorem local_faults {l a : 𝔸} (ha : a ≠ l) (K : Finset 𝔸) :
    (reading 𝔸).Faults (thread l) (emp, Kn.some K) :=
  Proofs.local_faults ha K

/-- The free lock can deliver the same two cells twice in the shared machine. -/
theorem shared_faults (l a : 𝔸) :
    (shared (HM 𝔸) (context l)).Faults (thread l) (cell2 l a, Free.some {()}) :=
  Proofs.shared_faults l a

/-- The shared fault starts within the lock invariant with an empty thread part. -/
theorem initial {l a : 𝔸} (ha : a ≠ l) :
    (cell2 l a, Free.some {()}) ∈ star (up Unit {emp}) (LockInv (locks (HM 𝔸) (context l))) :=
  (locks (HM 𝔸) (context l)).single_mem ⟨a, ha, rfl⟩

/-- The repaired rule rejects this client whatever postcondition is proposed. -/
theorem no_triple {l a : 𝔸} (ha : a ≠ l) (Q : Set (Unit × (Heap 𝔸 × Kn 𝔸))) :
    ¬ (reading 𝔸).Triple (thread l) (kn {emp}) Q :=
  fun t => (t (emp, Kn.some ∅) ⟨rfl, ∅, rfl⟩ _ _ (join_emp _)).1 (local_faults ha ∅)

/-- Two well-behaved clients can share exactly the lock used in the counterexample. -/
theorem two_roundTrips (l : 𝔸) :
    let L := context l
    let c := roundTrip (GS 𝔸) L ()
    let σ := scheduler L (heapSched.ghost (fun _ : Unit => Unit))
    let Q := restored L () {emp}
    (shared (HM 𝔸) L).Triple (σ.inter c c)
      (star (up Unit (star {emp} {emp})) (LockInv (locks (HM 𝔸) L)))
      (starPost (upPost Unit (parPost 𝔸 Q Q)) (LockInv (locks (HM 𝔸) L))) :=
  Proofs.two_roundTrips l

end Silmaril.SSA.RetainedNames.TwoReads
