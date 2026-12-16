module

public import Silmaril.SSA.RALockTranslation.Transfer.Defs
import Silmaril.Proofs.SSA.RALockTranslation.Transfer

/-! Separate acquire and release in Neel Krishnaswami's RA machine.
This Silmaril protocol reserves the designated lock view, keeping the
thread key throughout. See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A] {El : Srt → Type}
  [∀ i, Nominal A (El i)] {i : Srt} {P G : Set (Heap A)} {t d : Finset A}

omit [Infinite A] in
theorem supports_transfer (src dst : A) :
    Supports (↑({src, dst} : Finset A) : Set A) (transfer El src dst) :=
  Proofs.supports_transfer src dst

omit [Infinite A] in
theorem supports_reserve (l : A) : Supports (↑({l} : Finset A) : Set A) (reserve l) :=
  Proofs.supports_reserve l

/-- Move just h from src to dst. The donor keeps k and the receiver
keeps j. The partition is logical and the tree is independent of it. -/
theorem transfer_triple (src dst : A) (h k j : Heap A) (sep : Disjoint h.dom k.dom) :
    (raLockM A (Val A) El).Triple (transfer El src dst)
      (star (scA src (h.union k).val) (scA dst j.val))
      (starPost {r : Unit × WStore A (Val A) | r.2 ∈ scA dst (h.union j).val} (scA src k.val)) :=
  Proofs.transfer_triple src dst h k j sep

omit [Infinite A] in
/-- Combine finite support bounds for two separated heap predicates. -/
theorem supports_owned {P G : Set (Heap A)} (hp : Supports (↑t : Set A) P)
    (hg : Supports (↑d : Set A) G) : Supports (↑(t ∪ d) : Set A) (star P G) :=
  Proofs.supports_owned hp hg

/-- Open a critical section without changing the key used by private
code. The lock view itself is now a separately owned resource. -/
theorem borrow_triple (f : Fam A (El i) (WStore A (Val A))) (l τ : A)
    (take : ∀ a, f.sat a ⊆ pre l G) (hp : Supports (↑t : Set A) P) (hg : Supports (↑d : Set A) G) :
    (raLockM A (Val A) El).Triple (borrow f l τ) (pre τ P)
      (starPost {z : Unit × WStore A (Val A) | z.2 ∈ pre τ (star P G)} (reserve l)) :=
  Proofs.borrow_triple f l τ take hp hg

/-- Release to the designated key, given ownership of its reserved
view and a partition restoring the family. No premise about the
order in which locks were acquired. -/
theorem returnLock_triple (f : Fam A (El i) (WStore A (Val A))) (e : El i) (l τ : A)
    (hd : f.Determinate) (give : pre l G ⊆ f.sat e) (hp : Supports (↑t : Set A) P) :
    (raLockM A (Val A) El).Triple (returnLock f l τ)
      (star (pre τ (star P G)) (reserve l)) {q | q.2 ∈ pre τ P ∧ q.1 = e} :=
  Proofs.returnLock_triple f e l τ hd give hp

end SSA.RALockTranslation
