module

public import Silmaril.SSA.RALockTranslation.Hold.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Hold

/-! Framing a finite set of reserved lock views through Neel
Krishnaswami's named RA operations. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L X : Type} [DecidableEq A] [Infinite A] {El : Srt → Type}
  [∀ i, Nominal A (El i)] [DecidableEq L] [Nominal A X]
  {P : Set (Heap A)} {Q : Set (X × Heap A)} {s : Finset A} (g : Registry A L El)

/-- Reserve support is bounded by the keys of the held locks alone. -/
theorem supports_reserves (F : Finset L) :
    Supports (↑(F.image g.key) : Set A) (reserves g F) :=
  Proofs.supports_reserves g F

theorem supports_holding (τ : A) (F : Finset L) (hp : Supports (↑s : Set A) P) :
    Supports (↑(insert τ s ∪ F.image g.key) : Set A) (holding g τ P F) :=
  Proofs.supports_holding g τ F hp

/-- With no held locks, recover the original thread representation. -/
theorem holding_empty (τ : A) (P : Set (Heap A)) : holding g τ P ∅ = pre τ P :=
  Proofs.holding_empty g τ P

/-- Execute any supported key-preserving thread with all held views
framed. This includes arbitrary heap bodies with retirement. -/
theorem reserve_frame (τ : A) (F : Finset L)
    {b : Tree (raLockSig A (Val A) El).R X}
    (ht : (raLockM A (Val A) El).Thread (Registered g) b (pre τ P) (post τ Q)) :
    (raLockM A (Val A) El).Thread (Registered g) b (holding g τ P F)
      (starPost (post τ Q) (reserves g F)) :=
  Proofs.reserve_frame g τ F ht

/-- Add one reservation. The returned histories are current at τ. -/
theorem borrow_thread (i : L) (τ : A) (F : Finset L) (hi : i ∉ F) (hp : Supports (↑s : Set A) P) :
    (raLockM A (Val A) El).Thread (Registered g) (borrow (g.family i) (g.key i) τ)
      (holding g τ P F) {z | z.2 ∈ holding g τ (star P (guard (g.inv i))) (insert i F)} :=
  Proofs.borrow_thread g i τ F hi hp

/-- Return any one held resource. Remaining reservations are framed. -/
theorem returnLock_thread (i : L) (τ : A) (F : Finset L) (hi : i ∈ F) (hp : Supports (↑s : Set A) P) :
    (raLockM A (Val A) El).Thread (Registered g) (returnLock (g.family i) (g.key i) τ)
      (holding g τ (star P (guard (g.inv i))) F)
      {z | z.2 ∈ holding g τ P (F.erase i) ∧ z.1 = g.index i} :=
  Proofs.returnLock_thread g i τ F hi hp

end SSA.RALockTranslation
