module

public import Silmaril.SSA.RALockTranslation.Separate.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Separate

/-! Independent semantic lock contracts for Neel Krishnaswami's
heap threads and their RA counterparts (§§8.7, 9.4(d)).
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A] {El : Srt → Type}
  [∀ i, Nominal A (El i)] [DecidableEq L] {P R : Set (Heap A)} {s t : Finset A}
  {F : Fam A Unit (Heap A)}

/-- All fitting guard heaps enter. No prior release is required. -/
theorem takeOnly_iff (hp : Supports (↑s : Set A) P) (hr : Supports (↑t : Set A) R) :
    (heapThreads A).Triple (takeOnly F) P {z | z.2 ∈ R} ↔ star P (F.sat ()) ⊆ R :=
  Proofs.takeOnly_iff hp hr

/-- A heap exhale requires a real partition but no previous acquisition. -/
theorem giveOnly_iff (hd : F.Determinate) (hr : Supports (↑t : Set A) R) :
    (heapThreads A).Triple (giveOnly F) P {z | z.2 ∈ R} ↔ P ⊆ star R (F.sat ()) :=
  Proofs.giveOnly_iff hd hr

/-- Transfer a §8.7 take triple and record the newly held lock. -/
theorem borrow_of (g : Registry A L El) (i : L) (τ : A) (K : Finset L) (hi : i ∉ K)
    (hp : Supports (↑s : Set A) P) (hr : Supports (↑t : Set A) R)
    (tr : (heapThreads A).Triple (takeOnly (heapFamily (g.inv i))) P {z | z.2 ∈ R}) :
    (raLockM A (Val A) El).Thread (Registered g) (borrow (g.family i) (g.key i) τ)
      (holding g τ P K) {z | z.2 ∈ holding g τ R (insert i K)} :=
  Proofs.borrow_of g i τ K hi hp hr tr

/-- Transfer a §8.7 exhale triple, consuming one reservation. -/
theorem returnLock_of (g : Registry A L El) (i : L) (τ : A) (K : Finset L) (hi : i ∈ K)
    (hr : Supports (↑t : Set A) R)
    (tr : (heapThreads A).Triple (giveOnly (heapFamily (g.inv i))) P {z | z.2 ∈ R}) :
    (raLockM A (Val A) El).Thread (Registered g) (returnLock (g.family i) (g.key i) τ)
      (holding g τ P K) {z | z.2 ∈ holding g τ R (K.erase i) ∧ z.1 = g.index i} :=
  Proofs.returnLock_of g i τ K hi hr tr

/-- A sole current thread view cannot stand in for the lock's reserved
view. The fork can succeed, but the next join faults. -/
theorem returnLock_missing {τ l : A} (hne : τ ≠ l) {h : Heap A} {w : WStore A (Val A)}
    (hw : w ∈ scA τ h.val) :
    (raLockM A (Val A) One).Faults (returnLock (El := One) (i := ()) (resource l F) l τ) w :=
  Proofs.returnLock_missing hne hw

/-- A compatible heap can be given away without first taking it.
The same contract under the bare heap representation fails for
this RA release, regardless of the requested RA post. -/
theorem release_without_view (τ l : A) (hne : τ ≠ l) (hd : F.Determinate) {h : Heap A}
    (hh : h ∈ F.sat ()) (hτ : h.val τ = none) (R : Set (Unit × WStore A (Val A))) :
    (heapThreads A).Triple (giveOnly F) {h} {z | z.2 = Heap.empty} ∧
    ¬ (raLockM A (Val A) One).Triple (returnLock (El := One) (i := ()) (resource l F) l τ)
      (pre τ {h}) R :=
  Proofs.release_without_view τ l hne hd hh hτ R

end SSA.RALockTranslation
