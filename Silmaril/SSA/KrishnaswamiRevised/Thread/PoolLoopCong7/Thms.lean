module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong6.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqPool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong7.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- **The congruence of `≤` for loops under an invariant**, at the machine of threads of a model. -/
theorem poolDaggerLeRev (T : ThrModel I) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) : PoolDaggerLeRev T :=
  fun hJ hcs hcs' hc hc' hle _ _ _ hsd hx hm =>
    Pool.LeRev.dagger hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul (fun _ _ h => hJ h) hcs hcs' hc hc' hle hsd hx hm

/-- **The equality of pools**, as an equality of thread trees at a part: `EqSemRev.ofPool` at the
congruence for loops, which holds. -/
def EqSemRev.pool (T : ThrModel I) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) : EqSemRev T :=
  EqSemRev.ofPool T hE hI hW1 hL (poolDaggerLeRev T hE hI hW1 hL)

variable {T : ThrModel I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)

/-- An equation holds of the equality of pools if and only if both sides are valid and their pools
show the same. -/
theorem ceqReg_pool_iffRev {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
    {P : CAssn T Γ} :
    CEqRegRev (EqSemRev.pool T hE hI hW1 hL) L r r' P ↔
      CValidRegRev L r P ∧ CValidRegRev L r' P ∧ PoolEqAt r r' P :=
  ceqReg_ofPool_iffRev hE hI hW1 hL (poolDaggerLeRev T hE hI hW1 hL)

/-- **What the laws ask of pools.**  The equality of pools satisfies the laws if and only if, for
each instance of a law whose two sides are valid, the pools of the two sides show the same at
each part of the precondition. -/
theorem sat_pool_iffRev {Es : EffSem I} {𝓔 : CEffAlgRev T} {Ax : CAx T} {b : Bool} :
    (EqSemRev.pool T hE hI hW1 hL).Sat Es 𝓔 Ax b ↔
      ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ},
        CLawRev 𝓔 Ax (fun j => j.Valid Es) b L r r' P → CValidRegRev L r P → CValidRegRev L r' P →
        PoolEqAt r r' P :=
  sat_ofPool_iffRev hE hI hW1 hL (poolDaggerLeRev T hE hI hW1 hL)

end Ref

end SSA
