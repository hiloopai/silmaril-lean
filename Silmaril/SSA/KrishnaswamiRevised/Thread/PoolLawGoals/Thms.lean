module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawNewlock.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawRelease.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawAcquire.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawJoin.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawJoin.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawDetach.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawDetach.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawDetachFork.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawDetachFork.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.PoolLawGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawGoals.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

/-!
# Eleven fields of Neel Krishnaswami's revised thread and lock laws

For `SSA.Ref.poolLaw_detachReleaseRev`, the release clause of `SSA.Machine.SafeDRev`
supplies precision of the lock invariant. The theorem needs no separate precision
hypothesis. The four fields `forkJoin`, `forkFork`, `forkFirst` and `forkPast` of
`SSA.Ref.PoolThreadLawsRev` remain obligations at this source revision.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- The field `newlockDestroy` of `PoolThreadLawsRev`. -/
theorem poolLaw_newlockDestroyRev (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (R : T.Fml) (r : T.Tr X) :
    PoolEqTRev T (newlockT T R fun ℓ => destroyT T ℓ r) r := fun _ _ _ hs hs' =>
  Pool.EquivSRev.newlock_destroy hW1 (Model.mt_equivariant hE) T.sem_smul hs hs'

/-- The field `acquireAcquire` of `PoolThreadLawsRev`. -/
theorem poolLaw_acquireAcquireRev {X : Type} [Nominal 𝔸 X] (ℓ m : 𝔸) (r : T.Tr X) :
    PoolEqTRev T (acquireT T ℓ (acquireT T m r)) (acquireT T m (acquireT T ℓ r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.acquire_acquire hs hs'

/-- The field `acquireRelease` of `PoolThreadLawsRev`. -/
theorem poolLaw_acquireReleaseRev (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S}
    {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {m : WithTop ℕ} {O : Finset ℕ}
    (R : FmlIn T Γ) (v : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg)
    (hv : CValidRegRev L (.acquire v (.release v r))
      (((obsA T Γ m O).star (lockARev 1 one_pos (le_refl 1) v R)).star F))
    (hv' : CValidRegRev L r (((obsA T Γ m O).star (lockARev 1 one_pos (le_refl 1) v R)).star F)) :
    PoolEqAt (.acquire v (.release v r)) r
      (((obsA T Γ m O).star (lockARev 1 one_pos (le_refl 1) v R)).star F) :=
  proof_poolLaw_acquireReleaseRev hE hW1 R v r hv hv'

/-- The field `joinJoin` of `PoolThreadLawsRev`. -/
theorem poolLaw_joinJoinRev {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqTRev T (joinT T a (joinT T b r)) (joinT T b (joinT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.join_join hs hs'

/-- The field `detachJoin` of `PoolThreadLawsRev`. -/
theorem poolLaw_detachJoinRev {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqTRev T (detachT T a (joinT T b r)) (joinT T b (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .join) (by simp) (by simp) hs hs'

/-- The field `detachDetach` of `PoolThreadLawsRev`. -/
theorem poolLaw_detachDetachRev {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqTRev T (detachT T a (detachT T b r)) (detachT T b (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .detach) (by simp) (by simp) hs hs'

/-- The field `detachNewlock` of `PoolThreadLawsRev`. -/
theorem poolLaw_detachNewlockRev {X : Type} [Nominal 𝔸 X] (a : 𝔸) (R : T.Fml) (r : 𝔸 → T.Tr X) :
    PoolEqTRev T (detachT T a (newlockT T R r)) (newlockT T R fun ℓ => detachT T a (r ℓ)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .newlock) (by simp) (by simp) hs hs'

/-- The field `detachAcquire` of `PoolThreadLawsRev`. -/
theorem poolLaw_detachAcquireRev {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqTRev T (detachT T a (acquireT T ℓ r)) (acquireT T ℓ (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .acquire) (by simp) (by simp) hs hs'

/-- The field `detachRelease` of `PoolThreadLawsRev`. -/
theorem poolLaw_detachReleaseRev {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqTRev T (detachT T a (releaseT T ℓ r)) (releaseT T ℓ (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .release) (by simp) (by simp) hs hs'

/-- The field `detachDestroy` of `PoolThreadLawsRev`. -/
theorem poolLaw_detachDestroyRev {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqTRev T (detachT T a (destroyT T ℓ r)) (destroyT T ℓ (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .destroy) (by simp) (by simp) hs hs'

/-- The field `detachFork` of `PoolThreadLawsRev`. -/
theorem poolLaw_detachForkRev {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (a : 𝔸) (P Q : T.Fml)
    (c : T.Tr Z) (r : 𝔸 → T.Tr X) :
    PoolEqTRev T (detachT T a (forkT T P Q c r)) (forkT T P Q c fun b => detachT T a (r b)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_fork hs hs'

end Ref

end SSA
