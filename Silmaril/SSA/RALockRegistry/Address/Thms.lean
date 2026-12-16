module

public import Silmaril.SSA.RALockRegistry.Address.Defs
import Silmaril.Proofs.SSA.RALockRegistry.Address

/-! A fresh guarded location need not be the lock name or its view key.
Neel Krishnaswami, Threads §§2–4 and Parallel §9.4(d).
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockRegistry

open Nom SepAlg RAModelBridge
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {root ℓ x : A}
  {v : Val A} {m : Memory A} {D B : Finset A}

omit [Infinite A] in
theorem guarded_mono (n : ℕ) (D : Finset A) : Monotone (guarded n D) :=
  Proofs.guarded_mono n D

/-- This is a safe standard client from the empty part, for every
payload supported by the initial knowledge. -/
theorem allocateGuard_safe (n : ℕ) (hv : supp v ⊆ D) :
    (Std.model A).Mt.SafeD (Std.thr A).sem (guarded n D) (fun _ => ∅) D (allocateGuard v n) emp :=
  Proofs.allocateGuard_safe n hv

omit [Infinite A] in
/-- The nominal post needs no fresh name as a parameter. -/
theorem guardToken_support (n : ℕ) (D : Finset A) :
    Supports (↑D : Set A) (guardToken n D) :=
  Proofs.guardToken_support n D

/-- The framed contract of Threads §4.2(b) for a dynamically named
family. Its local post contains a token and its pool post projects the heap. -/
theorem allocateGuard_correct (n : ℕ) (hw : m.WF) (hd : insert root (supp m.heap) ⊆ D)
    (hv : supp v ⊆ D) :
    Correct root (startKnown (allocateGuard v n) m D) m.heap (Machine.plus (guardToken n D)) :=
  Proofs.allocateGuard_correct n hw hd hv

/-- Every fresh address (at clock zero) and distinct fresh lock ID
give a real RA exit. Publication copies the view after allocation. -/
theorem allocateGuard_exit (n : ℕ) (hw : m.WF) (hd : insert root (supp m.heap) ⊆ D)
    (hv : supp v ⊆ D) (hx : x ∉ D) (hz : m.clock.ts x = 0) (hl : ℓ ∉ insert x D) :
    ∃ d, Exits root (startKnown (allocateGuard v n) m D) {x, ℓ} x d ∧
      d.pool.lk.val ℓ = some .free ∧ d.known = insert ℓ (insert x D) ∧
      d.mem = (m.alloc root x v).publish root (.inr ℓ) :=
  Proofs.allocateGuard_exit n hw hd hv hx hz hl

omit [Infinite A] in
/-- For the pinned one-cell invariant the footprint includes the data
address even when the lock's view is represented by a different key. -/
theorem cell_footprint (l y : A) :
    footprint (RA.cellInv (𝕍 := Val A) y) l = {l, y} :=
  Proofs.cell_footprint l y

/-- A reply naming the key or a guarded location of a free entry
cannot match a privately bound reply even up to renaming. The view
key need not coincide with the lock ID or the address returned. -/
theorem private_reply_ne {Srt L : Type} {El : Srt → Type} [∀ s, Nominal A (El s)] [DecidableEq L]
    {g : RALockTranslation.Registry A L El} {i : L} {F : Finset L}
    {c : Tree (raLockSig A (Val A) El).R A}
    {P : Set (RA.WStore A (Val A) × Free L)} {Q : Set (A × (RA.WStore A (Val A) × Free L))}
    (hQ : ∀ z ∈ Q, z.2 ∈ Machine.LockInv g.locks) (tr : (Machine.lockMachine g.locks).Triple c P Q)
    {p f w : RA.WStore A (Val A) × Free L} (hp : p ∈ P) (hj : Join p f w)
    {y : A} {u : RA.WStore A (Val A)} {C : Finset A}
    (he : (Machine.lockMachine g.locks).Exits c w C y (u, Free.some F)) (hi : i ∈ F)
    (hy : y ∈ footprint (g.inv i) (g.key i)) (hx : x ∈ B) :
    Res.mk C y ≠ Res.mk B x :=
  Proofs.private_reply_ne hQ tr hp hj he hi hy hx

end SSA.RALockRegistry
