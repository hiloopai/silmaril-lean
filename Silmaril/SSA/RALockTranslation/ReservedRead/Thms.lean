module

public import Silmaril.SSA.RALockTranslation.Block.Thms
public import Silmaril.SSA.RALockTranslation.Move.Thms
import Silmaril.Proofs.SSA.RALockTranslation.ReservedRead

/-! Executing a specific loan on Neel Krishnaswami's local RA
machine (§9.4(d)). See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {g : Registry A L El} {i : L}
  {l τ n x : A} {v : Val A} {h k : Heap A} {p q w z : WStore A (Val A)} {B : Finset A}

/-- Every atomic RA step gives an exit of the local memory operation,
with exactly the same binders. -/
theorem mem_exit {a : (raSig A (Val A)).Act} {b : (raSig A (Val A)).R a}
    (st : (raW A (Val A)).Step (Tree.op a) w B (Tree.ret b) z) :
    (raLockM A (Val A) El).Exits (memOp El a) w B b z :=
  Proofs.mem_exit st

/-- Borrow any given compatible guard. The local machine
chooses the guard at acquisition. -/
theorem borrow_local (hk : k ∈ guard (g.inv i)) (hp : p ∈ scA τ h.val)
    (hq : q ∈ scA (g.key i) k.val) (hj : Join p q w) (D : Finset A) :
    ∃ n z, Disjoint {n} D ∧ z ∈ star (scA τ (k.union h).val) (reserve (g.key i)) ∧
      (raLockM A (Val A) El).Exits (borrow (g.family i) (g.key i) τ) p {n} () z :=
  Proofs.borrow_local hk hp hq hj D

/-- Return the indicated guard and keep the private heap, choosing
the temporary view fresh for any finite set. -/
theorem return_local (hk : k ∈ guard (g.inv i)) (sep : Disjoint k.dom h.dom)
    (hw : w ∈ star (scA τ (k.union h).val) (reserve (g.key i))) (D : Finset A) :
    ∃ n z, Disjoint {n} D ∧ z ∈ scA τ h.val ∧
      (raLockM A (Val A) El).Exits (returnLock (g.family i) (g.key i) τ) w {n} (g.index i) z :=
  Proofs.return_local hk sep hw D

omit [Infinite A] in
/-- The compiled read is one memory operation. -/
theorem headRead_body (τ x : A) :
    body El τ (headRead x) = memOp El (⟨.read, (τ, x)⟩ : (raSig A (Val A)).Act) :=
  Proofs.headRead_body τ x

/-- Every specified loan with a readable cell is realizable. Release
restores the same private heap at the same key. Both temporary
binders can be fresh for any specified finite set. -/
theorem reserved_read_exit (hk : k ∈ guard (g.inv i)) (hp : p ∈ scA τ h.val)
    (hq : q ∈ scA (g.key i) k.val) (hj : Join p q w) (hx : (k.union h).val x = some v) (D : Finset A) :
    ∃ n m z, n ≠ m ∧ Disjoint {n, m} D ∧ z ∈ scA τ h.val ∧
      (raLockM A (Val A) El).Exits (reservedBlock g τ [i] [i] (headRead x)) p {n, m} v z :=
  Proofs.reserved_read_exit hk hp hq hj hx D

end SSA.RALockTranslation
