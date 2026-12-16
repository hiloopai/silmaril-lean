module

public import Silmaril.SSA.RALockTranslation.PrivateAlias.Thms
public import Silmaril.SSA.RALockTranslation.Delivery.Thms
import Silmaril.Proofs.SSA.RALockTranslation.GlobalAlias

/-! Why a guard already present in Neel Krishnaswami's named lock
machine has different freshness constraints from a local loan.
See NOTICES/KrishnaswamiSSA and parallel §§8.7–8 and 9.4(d). -/

public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A Srt L : Type} [DecidableEq A] [Infinite A] [DecidableEq L]
  {El : Srt → Type} [∀ i, Nominal A (El i)] {g : Registry A L El} {i : L}
  {l τ x b : A} {H : Hist A (Val A)} {v u : Val A} {F : Finset L} {B C : Finset A}
  {p w z : WStore A (Val A)}

/-- Every old message contributes its payload and view names to
the support of the entire store. -/
theorem message_support {m : Msg A (Val A)} {t : ℕ} (hx : w.val.val x = some (.hist H))
    (hm : H.msg t = some m) : supp (𝔸 := A) m ⊆ supp (𝔸 := A) w.val :=
  Proofs.message_support hx hm

/-- A well-formed RA allocation avoids the entire store and the
allocated value. All pre-existing cells are preserved. -/
theorem allocation_store (st : (raW A (Val A)).Step (Tree.op ⟨.alloc, (τ, u)⟩) w B (Tree.ret b) z) :
    B = {b} ∧ b ∉ supp (𝔸 := A) w.val ∧ b ∉ supp u ∧
      ∃ U, w.val.val τ = some (.view U) ∧ z.val = w.val.put b (some (.hist (Hist.empty.add 0 (u, U)))) :=
  Proofs.allocation_store st

/-- When the lock sees the last value *before* allocation, an
adjacent successful borrow makes the next read see precisely that
value. It cannot be the newly allocated pointer. -/
theorem allocation_borrow_read {y : WStore A (Val A) × Free L}
    (hv : Visible p (g.key i) x H v)
    (st : (lockMachine g.locks).Step (memOp El ⟨.alloc, (τ, u)⟩)
      (p, Free.some F) B (Tree.ret b) (w, Free.some F))
    (ex : (lockMachine g.locks).Exits (borrow (g.family i) (g.key i) τ) (w, Free.some F) C () y) :
    v ≠ .name b ∧ ∀ D r, (∃ s, (lockMachine g.locks).Step
      (memOp El ⟨.read, (τ, x)⟩) y D (Tree.ret r) s) ↔ D = ∅ ∧ r = v :=
  Proofs.allocation_borrow_read hv st ex

/-- Every name bound on a completed registered run avoids *all*
the names of a message already present at entry. Interleavings
and subsequent overwrites are allowed. -/
theorem binders_avoid_message {X : Type} [Nominal A X] {c : Tree (raLockSig A (Val A) El).R X}
    {a : X} {y : WStore A (Val A) × Free L} {m : Msg A (Val A)} {t : ℕ}
    (ha : Acts (Registered g) c) (hx : w.val.val x = some (.hist H)) (hm : H.msg t = some m)
    (ex : (lockMachine g.locks).Exits c (w, Free.some F) B a y) :
    Disjoint B (supp (𝔸 := A) m) :=
  Proofs.binders_avoid_message ha hx hm ex

/-- On the named machine the *same tree* can return only an
initial message. None of its binders can occur in the reply.
No currency premise is needed. If the lock view was current,
the reply is forced to the last payload. -/
theorem named_allocation_read {G : Finset Unit} {y : WStore A (Val A) × Free Unit}
    (hx : w.val.val x = some (.hist H))
    (ex : (lockMachine (cellRegistry l x).locks).Exits (reservedAllocateThenTake l τ x)
      (w, Free.some G) B v y) :
    (∃ t U, H.msg t = some (v, U)) ∧ Disjoint B (supp (𝔸 := A) v) ∧
      (∀ u, Visible w l x H u → v = u) :=
  Proofs.named_allocation_read hx ex

end SSA.RALockTranslation
