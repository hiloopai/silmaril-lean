module

public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Lock.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Rules.Thms
import Silmaril.Proofs.SSA.KrishnaswamiProtocols.RA.Atomic.Lock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Lock.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

namespace LockFam

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {Q : Fam}
  {J : VAssn 𝔸 Fam Fml} {s : Finset 𝔸}

/-- `{ J } newlock_at { k. at₁(k, Q) }`. -/
theorem newlock_protocol (L : LockFam semR app Q J) (hmono : semR.Mono)
    (hprec : ∀ u, RPrecise semR (app Q u)) :
    Protocols.ATriple semR app s J (newlockAt Fml) fun k => atTok Fml 1 k Q :=
  (Protocols.ATriple.allocAt hmono hprec (by rw [Val.supp_num]; exact Finset.empty_subset s)).conseq
    subset_rfl (fun V => by rw [L.free V]) fun _ _ => subset_rfl

/-- `{ at_q(k, Q) ∗ J } unlock_at(k) { x. at_q(k, Q) ∗ ((x = 1 ∧ emp) ∨ (x = 0 ∧ J)) }`. -/
theorem unlock_protocol (L : LockFam semR app Q J) (hmono : semR.Mono) {q : ℚ} {k : 𝔸} (hk : k ∈ s) :
    Protocols.ATriple semR app s (vstar (atTok Fml q k Q) J) (unlockAt Fml k) fun x =>
      vstar (atTok Fml q k Q) fun V =>
        {p | (x = Val.num 1 ∧ p = emp) ∨ (x = Val.num 0 ∧ p ∈ J V)} :=
  proof_unlock_protocol L hmono hk

/-- `{ at_q(k, Q) ∗ J } unlock_at(k) { at_q(k, Q) }` when `J ∗ J` is false: the lock was held,
since the one who unlocks has `J`. -/
theorem unlock_excl (L : LockFam semR app Q J)
    (hmono : semR.Mono)
    (hJ : ∀ (V : RA.View 𝔸) (a b p : APart 𝔸 Fam Fml), a ∈ J V → b ∈ J V → ¬ Join a b p)
    {q : ℚ} {k : 𝔸} (hk : k ∈ s) :
    Protocols.ATriple semR app s (vstar (atTok Fml q k Q) J) (unlockAt Fml k) fun _ =>
      atTok Fml q k Q :=
  proof_unlock_excl L hmono hJ hk

/-- `{ at_q(k, Q) } lock_at(k) { at_q(k, Q) ∗ J }`.  A loop: taking a lock waits. -/
theorem lock_protocol (L : LockFam semR app Q J) (hmono : semR.Mono) {q : ℚ} {k : 𝔸} (hk : k ∈ s) :
    Protocols.ATriple semR app s (atTok Fml q k Q) (lockAt Fml k) fun _ => vstar (atTok Fml q k Q) J :=
  proof_lock_protocol L hmono hk

/-- `{ at₁(k, Q) } unshare(k) { x. k ↦ x ∗ ((x = 0 ∧ J) ∨ (x = 1 ∧ emp)) }`: the location is given
back, with `J` if the lock was free. -/
theorem destroy_protocol (L : LockFam semR app Q J) (hmono : semR.Mono) {k : 𝔸} (hk : k ∈ s) :
    Protocols.ATriple semR app s (atTok Fml 1 k Q) (opA Fml (.inr .unshare) k) fun x =>
      vstar (ptsTo Fam Fml k x) fun V =>
        {p | (x = Val.num 0 ∧ p ∈ J V) ∨ (x = Val.num 1 ∧ p = emp)} :=
  proof_destroy_protocol L hmono hk

end LockFam

end Atomic

end RAV

end SSA
