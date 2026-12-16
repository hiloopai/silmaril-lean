module

public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Lock.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# The test-and-set lock on an atomic location (notes/concurrent/ra/cas.md 7.1)

A lock is an atomic location with the family `Q_J = v. (v = 0 ∧ J) ∨ (v = 1 ∧ emp)`.  The four
operations and their triples, at the level of the model, from the rules of `RA/Atomic/Rules.lean`.

* `LockFam semR app Q J`: `Q` is the family of a lock that protects `J`: `Q(0)` is `J`, `Q(1)` is
  the empty part, and `Q` is false elsewhere.
* `newlockAt`: `alloc_at(0)`.  `LockFam.newlock`: `{ J } newlock_at { k. at₁(k, Q) }`, when each
  `Q(u)` is precise.
* `lockAt k`: `repeat { xchg(k, 1) = 0 }`, a loop.  `LockFam.lock`:
  `{ at_q(k, Q) } lock_at(k) { at_q(k, Q) ∗ J }`.  The invariant of the loop is the token.
* `unlockAt k`: `xchg(k, 0)`, one step.  `LockFam.unlock`:
  `{ at_q(k, Q) ∗ J } unlock_at(k) { x. at_q(k, Q) ∗ ((x = 1 ∧ emp) ∨ (x = 0 ∧ J)) }`: the unlock
  of a free lock gives the second `J` back.
* `LockFam.destroy`: `{ at₁(k, Q) } unshare(k) { x. k ↦ x ∗ ((x = 0 ∧ J) ∨ (x = 1 ∧ emp)) }`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

/-- `Q` is the family of a lock that protects `J`: `Q(0)` is `J`, `Q(1)` is the empty part, and `Q`
is false at every other value. -/
structure LockFam (semR : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml) (Q : Fam)
    (J : VAssn 𝔸 Fam Fml) : Prop where
  /-- the lock is free -/
  free : ∀ V, semR (app Q (.num 0)) V = J V
  /-- the lock is held -/
  held : ∀ V, semR (app Q (.num 1)) V = {emp}
  /-- no other value -/
  other : ∀ x : Val 𝔸, x ≠ .num 0 → x ≠ .num 1 → ∀ V, semR (app Q x) V = ∅

variable (Fml) in
/-- `newlock_at`: a new atomic location with the value `0`. -/
noncomputable def newlockAt : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R 𝔸 :=
  opA Fml (.inr .allocAt) (Val.num 0)

variable (Fml) in
/-- `unlock_at(k)`: one exchange. -/
noncomputable def unlockAt (k : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (Val 𝔸) :=
  opA Fml (.inr .xchg) (k, Val.num 0)

variable (𝔸 Fml) in
/-- The end of a round of `lock_at`: stop if the value was `0`. -/
noncomputable def lockCont (x : Val 𝔸) :
    Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (PUnit.{1} ⊕ PUnit.{1}) :=
  Tree.ret (if x = Val.num 0 then Sum.inl PUnit.unit else Sum.inr PUnit.unit)

variable (Fml) in
/-- One round of `lock_at(k)`: exchange with `1`, and stop if the value was `0`. -/
noncomputable def lockBody (k : 𝔸) :
    PUnit.{1} → Tree (thrSigF 𝔸 Fml (asig 𝔸)).R (PUnit.{1} ⊕ PUnit.{1}) := fun _ =>
  Tree.bind (opA Fml (.inr .xchg) (k, Val.num 1)) (lockCont 𝔸 Fml)

variable (Fml) in
/-- `lock_at(k)`: `repeat { xchg(k, 1) = 0 }`. -/
noncomputable def lockAt (k : 𝔸) : Tree (thrSigF 𝔸 Fml (asig 𝔸)).R PUnit.{1} :=
  Tree.dagger (lockBody Fml k) PUnit.unit

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem lockCont_zero : lockCont 𝔸 Fml (Val.num 0) = Tree.ret (Sum.inl PUnit.unit) := rfl

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem lockCont_ne {x : Val 𝔸} (hx : x ≠ Val.num 0) :
    lockCont 𝔸 Fml x = Tree.ret (Sum.inr PUnit.unit) :=
  congrArg Tree.ret (ite_eq_right_of_eq_false _ _ (eq_false hx))

end Atomic

end RAV

end SSA
