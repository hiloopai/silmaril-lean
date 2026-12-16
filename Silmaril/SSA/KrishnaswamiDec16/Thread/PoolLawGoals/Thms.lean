module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawDetachFork.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkFork.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Thread.PoolLawGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawGoals.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

/-- The field `newlockDestroy` of `PoolThreadLaws`. -/
theorem poolLaw_newlockDestroyD16 (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (R : T.Fml) (r : T.Tr X) :
    PoolEqTD16 T (newlockTD16 T R fun ℓ => destroyTD16 T ℓ r) r := fun _ _ _ hs hs' =>
  Pool.EquivSRev.newlock_destroy hW1 (ModelD16.mt_equivariant hE) T.sem_smul hs hs'

/-- The field `acquireAcquire` of `PoolThreadLaws`. -/
theorem poolLaw_acquireAcquireD16 {X : Type} [Nominal 𝔸 X] (ℓ m : 𝔸) (r : T.Tr X) :
    PoolEqTD16 T (acquireTD16 T ℓ (acquireTD16 T m r)) (acquireTD16 T m (acquireTD16 T ℓ r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.acquire_acquire hs hs'

/-- The field `acquireRelease` of `PoolThreadLaws`. -/
theorem poolLaw_acquireReleaseD16 (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S}
    {l : S.LTy} {L : LTyRD16 T.parts Γ l} {F : CAssnD16 T Γ} {m : WithTop ℕ} {O : Finset ℕ}
    (R : FmlInD16 T Γ) (v : Tm S .pure Γ (.base T.lck)) (r : CTmD16 T Γ l .reg)
    (hv : CValidRegD16 L (.acquire v (.release v r))
      (((obsAD16 T Γ m O).star (lockAD16 1 one_pos (le_refl 1) v R)).star F))
    (hv' : CValidRegD16 L r (((obsAD16 T Γ m O).star (lockAD16 1 one_pos (le_refl 1) v R)).star F)) :
    PoolEqAtD16 (.acquire v (.release v r)) r
      (((obsAD16 T Γ m O).star (lockAD16 1 one_pos (le_refl 1) v R)).star F) :=
  proof_poolLaw_acquireReleaseD16 hE hW1 R v r hv hv'

/-- The field `joinJoin` of `PoolThreadLaws`. -/
theorem poolLaw_joinJoinD16 {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqTD16 T (joinTD16 T a (joinTD16 T b r)) (joinTD16 T b (joinTD16 T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.join_join hs hs'

/-- The field `detachJoin` of `PoolThreadLaws`. -/
theorem poolLaw_detachJoinD16 {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqTD16 T (detachTD16 T a (joinTD16 T b r)) (joinTD16 T b (detachTD16 T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .join) (by simp) (by simp) hs hs'

/-- The field `detachDetach` of `PoolThreadLaws`. -/
theorem poolLaw_detachDetachD16 {X : Type} [Nominal 𝔸 X] (a b : 𝔸) (r : T.Tr X) :
    PoolEqTD16 T (detachTD16 T a (detachTD16 T b r)) (detachTD16 T b (detachTD16 T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .detach) (by simp) (by simp) hs hs'

/-- The field `detachNewlock` of `PoolThreadLaws`. -/
theorem poolLaw_detachNewlockD16 {X : Type} [Nominal 𝔸 X] (a : 𝔸) (R : T.Fml) (r : 𝔸 → T.Tr X) :
    PoolEqTD16 T (detachTD16 T a (newlockTD16 T R r)) (newlockTD16 T R fun ℓ => detachTD16 T a (r ℓ)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .newlock) (by simp) (by simp) hs hs'

/-- The field `detachAcquire` of `PoolThreadLaws`. -/
theorem poolLaw_detachAcquireD16 {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqTD16 T (detachTD16 T a (acquireTD16 T ℓ r)) (acquireTD16 T ℓ (detachTD16 T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .acquire) (by simp) (by simp) hs hs'

/-- The field `detachRelease` of `PoolThreadLaws`. -/
theorem poolLaw_detachReleaseD16 {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqTD16 T (detachTD16 T a (releaseTD16 T ℓ r)) (releaseTD16 T ℓ (detachTD16 T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .release) (by simp) (by simp) hs hs'

/-- The field `detachDestroy` of `PoolThreadLaws`. -/
theorem poolLaw_detachDestroyD16 {X : Type} [Nominal 𝔸 X] (a ℓ : 𝔸) (r : T.Tr X) :
    PoolEqTD16 T (detachTD16 T a (destroyTD16 T ℓ r)) (destroyTD16 T ℓ (detachTD16 T a r)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_past (k := .destroy) (by simp) (by simp) hs hs'

/-- The field `detachFork` of `PoolThreadLaws`. -/
theorem poolLaw_detachForkD16 {X Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Z] (a : 𝔸) (P Q : T.Fml)
    (c : T.Tr Z) (r : 𝔸 → T.Tr X) :
    PoolEqTD16 T (detachTD16 T a (forkTD16 T P Q c r)) (forkTD16 T P Q c fun b => detachTD16 T a (r b)) :=
  fun _ _ _ hs hs' => Pool.EquivSRev.detach_fork hs hs'

/-- The field `forkJoin` of `PoolThreadLaws`. -/
theorem poolLaw_forkJoin (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X Z : Type}
    [Nominal 𝔸 X] [Nominal 𝔸 Z] (P Q : T.Fml) (c : T.Tr Z) (r : T.Tr X) (hc : Tree.ChildStops c) :
    PoolEqTD16 T (forkTD16 T P Q c fun a => joinTD16 T a r) (Tree.bind c fun _ => r) :=
  proof_poolLaw_forkJoin hE hW1 P Q c r hc

/-- The field `forkFork` of `PoolThreadLaws`. -/
theorem poolLaw_forkFork (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X Z₁ Z₂ : Type}
    [Nominal 𝔸 X] [Nominal 𝔸 Z₁] [Nominal 𝔸 Z₂] (P₁ Q₁ P₂ Q₂ : T.Fml) (c₁ : T.Tr Z₁)
    (c₂ : T.Tr Z₂) (r : 𝔸 → 𝔸 → T.Tr X) :
    PoolEqTD16 T (forkTD16 T P₁ Q₁ c₁ fun a => forkTD16 T P₂ Q₂ c₂ fun b => r a b)
      (forkTD16 T P₂ Q₂ c₂ fun b => forkTD16 T P₁ Q₁ c₁ fun a => r a b) :=
  fun _ _ _ hs hs' =>
    Pool.EquivSRev.fork_fork hW1 (ModelD16.mt_equivariant hE) T.sem_smul hs hs'

end Ref

end SSA
