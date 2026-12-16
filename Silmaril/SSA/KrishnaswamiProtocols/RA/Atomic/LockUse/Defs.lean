module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Flip.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/LockUse.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

/-!
# A lock that protects one cell, used by one thread (notes/concurrent/ra/cas.md 7.5)

```
lock_use() = let c = alloc(0); let k = newlock_at[∃b. c ↦ b]();
             lock_at(k); write(c, 1); unlock_at(k);
             lock_at(k); let r = read(c); unlock_at(k); ret r
```

The triple `{ emp } lock_use() { r. r = 0 ∨ r = 1 }` (`FlipSem.lockUse_triple`), from the triples of
the test-and-set lock (`RA/Atomic/Lock.lean`) and of `read` and `write` on the cell that the lock
protects (`RA/Atomic/Flip.lean`).  The token of the lock is left at the end: the postcondition is of
the result alone.  It is stated for a meaning with what `flip_at` uses (`FlipSem`), of which it uses
the family of the lock.

* `useEnd`, `useTail`, `useBody`, `useLock`, `lockUse`: the pieces of the program as functions of
  their names; each is equivariant (`smul_useEnd`, …).
* `FlipSem.useEnd_triple`, `useTail_triple`, `useBody_triple`, `useLock_triple`, `lockUse_triple`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-! ## The program -/

section Prog

variable (Fml)

/-- `unlock_at(k); ret r`. -/
noncomputable def useEnd (k : 𝔸) (r : Val 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (unlockAt Fml k) fun _ => Tree.ret r

/-- `lock_at(k); let r = read(c); unlock_at(k); ret r`. -/
noncomputable def useTail (k c : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (lockAt Fml k) fun _ => Tree.bind (opA Fml (.inl SEOpD16.read) c) (useEnd Fml k)

/-- `lock_at(k); write(c, 1); unlock_at(k); …`. -/
noncomputable def useBody (k c : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (childBody Fml k c (Val.num 1)) fun _ => useTail Fml k c

/-- `let k = newlock_at(); …`. -/
noncomputable def useLock (c : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (newlockAt Fml) fun k => useBody Fml k c

/-- **`lock_use`.** -/
noncomputable def lockUse : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (opA Fml (.inl SEOpD16.alloc) (Val.num 0)) fun c => useLock Fml c

end Prog

/-! ## The pieces are equivariant -/

omit [Infinite 𝔸] in
theorem smul_useEnd (π : FinPerm 𝔸) (k : 𝔸) (r : Val 𝔸) :
    π • useEnd Fml k r = useEnd Fml (π k) (π • r) := by
  have e : π • unlockAt Fml k = unlockAt Fml (π k) := smul_opA π _ _
  unfold useEnd
  rw [smul_seq, e, Tree.smul_ret]

omit [Infinite 𝔸] in
theorem useEnd_funSupports {k : 𝔸} {D : Finset 𝔸} (hk : k ∈ D) :
    FunSupports (↑D : Set 𝔸) (useEnd Fml k) := fun π hπ r => by
  rw [smul_useEnd, hπ k hk]

end Atomic

end RAV

end SSA
