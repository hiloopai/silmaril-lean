module

public import Silmaril.SSA.Refinement.RunUniformity.Typed.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqPoolThr.Thms
public import Silmaril.SSA.Refinement.UniformSwap.Standard.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Std.EqTEqEff.Thms
import Silmaril.SSA.Refinement.TypedEndpoints.Examples.Thms

/-!
# The revised standard-heap square

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.RunOrder.SC.Std

open _root_.SSA.Designated _root_.SSA.Designated.SC _root_.SSA.Designated.SC.Std
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer
open _root_.SSA.Designated.Ref.UniformSwap
open Nom Pool SepAlg Pool.PoolTraces.History
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {Γ : Ctx sigD16} {ξ : Comp Γ}
  {l k m m' : sigD16.LTy} {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {M : LTyR (thr A).parts Γ m} {M' : LTyR (thr A).parts Γ m'} {s : CTm (thr A) Γ ξ l (.lab k)}
  {h : CTm (thr A) Γ ξ m' (.lab m)} {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)}
  {t' : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

namespace Proofs

theorem detSound_std : (poolEq A).DetSound (effSem A) := by
  refine fun _ low nb ht high dt _ eq => ?_
  obtain ⟨old, runs⟩ := Guarded.det_pool_runs equivariantD16 noInventD16 Heap.w1 localActD16
    _root_.SSA.Refinement.TypedEndpoints.standard_I0 low nb ht high dt (ceqReg_pool_of_poolEq eq)
  exact fun γ q h D hg hp => ⟨(old γ q h D hg hp).1, (old γ q h D hg hp).2.1, runs γ q h D hg hp⟩

theorem validLabel_of_der {u : CTm (thr A) Γ ξ l (.lab m)}
    (d : RunOrder.Ref.CDer (specs A).lift (eff A) (ax A) (.lab .part L u M)) : CValidLab L u M := by
  exact (d.valid equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid
    (EffGens.std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff A) (eff_actValid A))
    (teqEq A) sat_teqEq_inner keepsEff_teqEq detSound_teqEq unif_teqEq).1

end Proofs

end SSA.RunOrder.SC.Std
