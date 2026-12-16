module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqTEq.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawJoin.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawDetachFork.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawGoals.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See NOTICES/KrishnaswamiSSA. -/

/-!
# Pool laws for the original safety judgment

Neel Krishnaswami’s proofs of `joinJoin` and the seven `detach` laws complement
`newlockDestroy`, `acquireAcquire` and `acquireRelease` from the pinned header.
Here `SafeD` is the judgment at `80df7ea`. Its release clause does not require
a precise lock invariant. The Silmaril adaptation makes this assumption explicit
in `Ref.poolLaw_detachRelease`. The new specialization `Std.poolLaw_detachRelease`
discharges it with `Std.thr_precise`.
-/

public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- The field `joinJoin` of `PoolThreadLaws`. -/
theorem poolLaw_joinJoin {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqT T (joinT T a (joinT T b r)) (joinT T b (joinT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivS.join_join hs hs'

/-- The field `detachJoin` of `PoolThreadLaws`. -/
theorem poolLaw_detachJoin {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqT T (detachT T a (joinT T b r)) (joinT T b (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivS.detach_past (k := .join) (by simp) (by simp) (by simp) hs hs'

/-- The field `detachDetach` of `PoolThreadLaws`. -/
theorem poolLaw_detachDetach {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqT T (detachT T a (detachT T b r)) (detachT T b (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivS.detach_past (k := .detach) (by simp) (by simp) (by simp) hs hs'

/-- The field `detachNewlock` of `PoolThreadLaws`. -/
theorem poolLaw_detachNewlock {X : Type} [Nominal 𝔸 X] (a : 𝔸) (R : T.Fml) (r : 𝔸 → T.Tr X) :
    PoolEqT T (detachT T a (newlockT T R r)) (newlockT T R fun ℓ => detachT T a (r ℓ)) :=
  fun _ _ _ hs hs' => Pool.EquivS.detach_past (k := .newlock) (by simp) (by simp) (by simp) hs hs'

/-- The field `detachAcquire` of `PoolThreadLaws`. -/
theorem poolLaw_detachAcquire {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqT T (detachT T a (acquireT T ℓ r)) (acquireT T ℓ (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivS.detach_past (k := .acquire) (by simp) (by simp) (by simp) hs hs'

/-- The `detachRelease` law when lock invariants are precise in every part. -/
theorem poolLaw_detachRelease (hLP : ∀ p, LocksPrecise T.sem p) {X : Type}
    [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqT T (detachT T a (releaseT T ℓ r)) (releaseT T ℓ (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivS.detach_past (k := .release) (fun _ => hLP _) (by simp) (by simp) hs hs'

/-- The field `detachDestroy` of `PoolThreadLaws`. -/
theorem poolLaw_detachDestroy {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqT T (detachT T a (destroyT T ℓ r)) (destroyT T ℓ (detachT T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivS.detach_past (k := .destroy) (by simp) (by simp) (by simp) hs hs'

/-- The field `detachFork` of `PoolThreadLaws`. -/
theorem poolLaw_detachFork {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (a : 𝔸) (P Q : T.Fml)
    (c : T.Tr Z) (r : 𝔸 → T.Tr X) :
    PoolEqT T (detachT T a (forkT T P Q c r)) (forkT T P Q c fun b => detachT T a (r b)) :=
  fun _ _ _ hs hs' => Pool.EquivS.detach_fork hs hs'

end Ref

namespace Std

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Release commutes with detach in the original standard model. -/
theorem poolLaw_detachRelease {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : (thr 𝔸).Tr X) :
    PoolEqT (thr 𝔸) (detachT (thr 𝔸) a (releaseT (thr 𝔸) ℓ r))
      (releaseT (thr 𝔸) ℓ (detachT (thr 𝔸) a r)) :=
  Ref.poolLaw_detachRelease (locksPrecise_of_precise thr_precise) a ℓ r

end Std

end SSA
