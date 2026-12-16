module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawNewlock.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawRelease.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLawAcquire.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolLawGoals

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawGoals.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The laws of locks, as the goals ask them (`Conc/EqPoolGoals`; theorems.md (L2))

Three fields of `PoolThreadLaws`, at a model of threads.

* `poolLaw_newlockDestroy`: the field `newlockDestroy`.
* `poolLaw_acquireAcquire`: the field `acquireAcquire`.
* `poolLaw_acquireRelease`: the field `acquireRelease`.  A part of `obs(m, O) ∗ lock₁(v, R) ∗ F` has the whole
  cell of the lock, not held.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- The field `newlockDestroy` of `PoolThreadLaws`. -/
theorem poolLaw_newlockDestroy (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {X : Type}
    [Nominal 𝔸 X] (R : T.Fml) (r : T.Tr X) :
    PoolEqT T (newlockT T R fun ℓ => destroyT T ℓ r) r := fun _ _ _ hs hs' =>
  Pool.EquivS.newlock_destroy hW1 (Model.mt_equivariant hE) T.sem_smul hs hs'

/-- The field `acquireAcquire` of `PoolThreadLaws`. -/
theorem poolLaw_acquireAcquire {X : Type} [Nominal 𝔸 X] (ℓ m : 𝔸) (r : T.Tr X) :
    PoolEqT T (acquireT T ℓ (acquireT T m r)) (acquireT T m (acquireT T ℓ r)) :=
  fun _ _ _ hs hs' => Pool.EquivS.acquire_acquire hs hs'

/-- The field `acquireRelease` of `PoolThreadLaws`. -/
theorem poolLaw_acquireRelease (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S}
    {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {m : WithTop ℕ} {O : Finset ℕ}
    (R : FmlIn T Γ) (v : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg)
    (hv : CValidReg L (.acquire v (.release v r))
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v R)).star F))
    (hv' : CValidReg L r (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v R)).star F)) :
    PoolEqAt (.acquire v (.release v r)) r
      (((obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v R)).star F) :=
  proof_poolLaw_acquireRelease hE hW1 R v r hv hv'

end Ref

end SSA
