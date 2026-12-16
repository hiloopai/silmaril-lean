module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.LockUse.Thms
public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.LockCas.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/LockCasUse.lean
   Revision 23870e57b5cdd0dd9ca090d0188d955921877f3e. See docs/ssa/ssa-v2/krishnaswami-cas-use.md. -/

/-!
# A lock taken by `cas`, used by one thread (notes/concurrent/ra/cas.md 7.5)

```
lock_cas_use() = let c = alloc(0); let k = newlock_at[∃b. c ↦ b]();
                 repeat { cas(k, 0, 1) = ιr () }; let r = read(c); unlock_at(k); ret r
```

The triple `{ emp } lock_cas_use() { r. r = 0 ∨ r = 1 }`, from `LockFam.lockCas` and the pieces of
`RA/Atomic/LockUse.lean`.  The lock is the one of `lock_use`, with the same family; only the way it
is taken differs.

* `casTail`, `casLock`, `lockCasUse`: the pieces, each equivariant.
* `FlipSem.casTail_triple`, `casLock_triple`, `lockCasUse_triple`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

section Prog

variable (Fml)

/-- `lock_at(k)` by `cas`; `let r = read(c); unlock_at(k); ret r`. -/
noncomputable def casTail (k c : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (lockAtCas Fml k) fun _ => Tree.bind (opA Fml (.inl SEOpD16.read) c) (useEnd Fml k)

/-- `let k = newlock_at(); …`. -/
noncomputable def casLock (c : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (newlockAt Fml) fun k => casTail Fml k c

/-- **`lock_cas_use`.** -/
noncomputable def lockCasUse : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  Tree.bind (opA Fml (.inl SEOpD16.alloc) (Val.num 0)) fun c => casLock Fml c

end Prog

end Atomic

end RAV

end SSA
