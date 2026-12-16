module

public import Silmaril.SSA.RALockTranslation.Order.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Order

/-! Acquire and release lists with independent order in Neel Krishnaswami's
RA lock machine. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Srt L : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {El : Srt → Type} [∀ i, Nominal A (El i)] [DecidableEq L]
  {P : Set (Heap A)} {Q : Set (X × Heap A)} {s t : Finset A}
  {U : Set (WStore A (Val A))} {V : Set (X × WStore A (Val A))}
  {b : Tree (raLockSig A (Val A) El).R X} (g : Registry A L El)

theorem supports_heldPost (τ : A) (K : Finset L) (ht : Supports (↑t : Set A) Q) :
    Supports (↑(insert τ t ∪ K.image g.key) : Set A) (heldPost g τ Q K) :=
  Proofs.supports_heldPost g τ K ht

omit [Nominal A X] in
theorem heldPost_empty (τ : A) (Q : Set (X × Heap A)) : heldPost g τ Q ∅ = post τ Q :=
  Proofs.heldPost_empty g τ Q

/-- Borrow a list disjoint from the incoming held set. The body may
leave any of these locks held at exit. -/
theorem borrowAll_thread (τ : A) (is : List L) (K : Finset L) (nd : is.Nodup)
    (dis : Disjoint is.toFinset K) (hp : Supports (↑s : Set A) P)
    (hb : (raLockM A (Val A) El).Thread (Registered g) b
      (holding g τ (lent g is P) (is.toFinset ∪ K)) V) :
    (raLockM A (Val A) El).Thread (Registered g) (borrowAll g τ b is) (holding g τ P K) V :=
  Proofs.borrowAll_thread g τ is K nd dis hp hb

/-- Return the listed locks in reverse order, framing the outgoing
held set. The acquisition order is immaterial to this rule. -/
theorem returnAll_thread (τ : A) (js : List L) (K : Finset L) (nd : js.Nodup)
    (dis : Disjoint js.toFinset K) (ht : Supports (↑t : Set A) Q)
    (hb : (raLockM A (Val A) El).Thread (Registered g) b U
      (heldPost g τ (restored g js Q) (js.toFinset ∪ K))) :
    (raLockM A (Val A) El).Thread (Registered g) (returnAll g τ b js) U (heldPost g τ Q K) :=
  Proofs.returnAll_thread g τ js K nd dis ht hb

end SSA.RALockTranslation
