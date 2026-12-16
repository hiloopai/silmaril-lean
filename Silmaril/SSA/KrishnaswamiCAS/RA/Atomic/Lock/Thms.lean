module

public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Lock.Defs
import Silmaril.Proofs.SSA.KrishnaswamiCAS.RA.Atomic.Lock

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Lock.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

omit [Infinite 𝔸] in
theorem lockCont_funSupports (s : Set 𝔸) : FunSupports s (lockCont 𝔸 Fml) :=
  proof_lockCont_funSupports s

theorem lockBody_funSupports (k : 𝔸) :
    FunSupports (↑({k} : Finset 𝔸) : Set 𝔸) (lockBody Fml k) :=
  proof_lockBody_funSupports k

namespace LockFam

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {Q : Fam}
  {J : VAssn 𝔸 Fam Fml} {s : Finset 𝔸}

/-- What the lock protects grows with the view. -/
theorem mono (L : LockFam semR app Q J) (hmono : semR.Mono) : J.Mono :=
  proof_mono L hmono

/-- `{ J } newlock_at { k. at₁(k, Q) }`. -/
theorem newlock (L : LockFam semR app Q J) (hmono : semR.Mono) (hQ : supp (𝔸 := 𝔸) Q ⊆ s)
    (hprec : ∀ u, RPrecise semR (app Q u)) :
    ATriple semR app s J (newlockAt Fml) fun k => atTok Fml 1 k Q :=
  (ATriple.allocAt hmono hQ hprec (by rw [Val.supp_num]; exact Finset.empty_subset s)).conseq
    subset_rfl (fun V => by rw [L.free V]) fun _ _ => subset_rfl

/-- `{ at_q(k, Q) ∗ J } unlock_at(k) { x. at_q(k, Q) ∗ ((x = 1 ∧ emp) ∨ (x = 0 ∧ J)) }`. -/
theorem unlock (L : LockFam semR app Q J) (hmono : semR.Mono) {q : ℚ} {k : 𝔸} (hk : k ∈ s) :
    ATriple semR app s (vstar (atTok Fml q k Q) J) (unlockAt Fml k) fun x =>
      vstar (atTok Fml q k Q) fun V =>
        {p | (x = Val.num 1 ∧ p = emp) ∨ (x = Val.num 0 ∧ p ∈ J V)} :=
  proof_unlock L hmono hk

/-- `{ at_q(k, Q) } lock_at(k) { at_q(k, Q) ∗ J }`.  A loop: taking a lock waits. -/
theorem lock (L : LockFam semR app Q J) (hmono : semR.Mono) {q : ℚ} {k : 𝔸} (hk : k ∈ s) :
    ATriple semR app s (atTok Fml q k Q) (lockAt Fml k) fun _ => vstar (atTok Fml q k Q) J :=
  proof_lock L hmono hk

/-- `{ at₁(k, Q) } unshare(k) { x. k ↦ x ∗ ((x = 0 ∧ J) ∨ (x = 1 ∧ emp)) }`: the location is given
back, with `J` if the lock was free. -/
theorem destroy (L : LockFam semR app Q J) (hmono : semR.Mono) {k : 𝔸} (hk : k ∈ s) :
    ATriple semR app s (atTok Fml 1 k Q) (opA Fml (.inr .unshare) k) fun x =>
      vstar (ptsTo Fam Fml k x) fun V =>
        {p | (x = Val.num 0 ∧ p ∈ J V) ∨ (x = Val.num 1 ∧ p = emp)} :=
  proof_destroy L hmono hk

end LockFam

end Atomic

end RAV

end SSA
