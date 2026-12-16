module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLoopCong6.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong7.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- **The congruence of `≤` for loops under an invariant**, at the machine of threads of a model. -/
theorem poolDaggerLeD16 (T : ThrModelD16 I) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) : PoolDaggerLeD16 T :=
  fun hJ hcs hcs' hc hc' hle _ _ _ hsd hx hm =>
    Pool.LeRev.dagger hW1 (ModelD16.mt_persAct hL hW1) (ModelD16.mt_equivariant hE)
      (ModelD16.mt_noInvent hI hW1) T.sem_smul (fun _ _ h => hJ h) hcs hcs' hc hc' hle hsd hx hm

/-- **The equality of pools**, as an equality of thread trees at a part: `EqSem.ofPool` at the
congruence for loops, which holds. -/
def EqSemD16.pool (T : ThrModelD16 I) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) : EqSemD16 T :=
  EqSemD16.ofPool T hE hI hW1 hL (poolDaggerLeD16 T hE hI hW1 hL)

variable {T : ThrModelD16 I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)

/-- An equation holds of the equality of pools if and only if both sides are valid and their pools
show the same. -/
theorem ceqReg_pool_iffD16 {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg}
    {P : CAssnD16 T Γ} :
    CEqRegD16 (EqSemD16.pool T hE hI hW1 hL) L r r' P ↔
      CValidRegD16 L r P ∧ CValidRegD16 L r' P ∧ PoolEqAtD16 r r' P :=
  ceqReg_ofPool_iffD16 hE hI hW1 hL (poolDaggerLeD16 T hE hI hW1 hL)

/-- **What the laws ask of pools.**  The equality of pools satisfies the laws if and only if, for
each instance of a law whose two sides are valid, the pools of the two sides show the same at
each part of the precondition. -/
theorem sat_pool_iffD16 {Es : EffSemD16 I} {𝓔 : CEffAlgD16 T} {Ax : CAxD16 T} {b : Bool} :
    (EqSemD16.pool T hE hI hW1 hL).Sat Es 𝓔 Ax b ↔
      ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ},
        CLawD16 𝓔 Ax (fun j => j.Valid Es) b L r r' P → CValidRegD16 L r P → CValidRegD16 L r' P →
        PoolEqAtD16 r r' P :=
  sat_ofPool_iffD16 hE hI hW1 hL (poolDaggerLeD16 T hE hI hW1 hL)

end Ref

end SSA
