module

public import Silmaril.SSA.RunCong.Interface.EqPoolRuns.Thms
public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolLeRLoopRuns.Thms

/-!
# The SC pool instance on valid runs

Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Conc/EqPoolRuns.lean`
at `5681a2c5c2862dfde90b9e54086289850220bc8f`.
The two declarations extend the conditional instance at `19b93989`.
See `docs/ssa/ssa-v2/comparisons/run-cong-interface.md`.
-/

@[expose] public section
namespace SSA.Designated.SC
open Nom SepAlg SSA.Designated.Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- **The two infinite clauses of the congruence for loops, on runs**, at the machine of threads of
a model: `Pool.ShowsInfS.dagger_runs`.  The hypotheses are those of `EqSemRuns.ofPool`. -/
theorem _root_.SSA.Ref.poolDaggerInf (T : ThrModel I.toInterpretation 𝒩) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) : PoolDaggerInf T :=
  fun hJ hcs hcs' hc hc' hle _ _ _ hsd hx hm =>
    Pool.ShowsInfS.dagger_runs hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul (fun _ _ h => hJ h) hcs hcs' hc hc' hle hsd hx hm

export _root_.SSA.Ref (poolDaggerInf)

/-- **The equality of pools on runs, for trees valid on runs, as an instance of the interface on
runs**: `EqSemRuns.ofPool` at the two infinite clauses of the congruence for loops, which hold.  With
(S) for (R): `EqSem.pool` (`SC/Conc/EqPoolR.lean`). -/
def _root_.SSA.SC.EqSemRuns.pool (T : ThrModel I.toInterpretation 𝒩) (hE : I.mach.Equivariant)
    (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) : EqSemRuns T :=
  EqSemRuns.ofPool T hE hI hW1 hL (poolDaggerInf T hE hI hW1 hL)

namespace EqSemRuns
export _root_.SSA.SC.EqSemRuns (pool)
end EqSemRuns
end SSA.Designated.SC

namespace SSA.SC
export _root_.SSA.Ref (poolDaggerInf)
end SSA.SC
