module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqPool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong7.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The congruence of `≤` for loops, at the machine of threads of a model

* `Ref.poolDaggerLe`: `PoolDaggerLe T` (`Conc/EqPool`) holds of every model of threads `T` over a
  model whose machine is equivariant, invents no name and has local actions, with (W1).  It is
  `Pool.Le.dagger` (`PoolLoopCong6`) at the machine `I.Mt`; the hypotheses are those of
  `EqSem.ofPool`.
* `Ref.EqSem.pool T hE hI hW1 hL`: **the equality of pools as an instance of the interface**, with no
  hypothesis on loops.  It is `EqSem.ofPool` at `poolDaggerLe`, so what is proved of `EqSem.ofPool`
  at any proof of the congruence is proved of it.
* `Ref.ceqReg_pool_iff`, `Ref.sat_pool_iff`: what an equation, and the laws, say of the instance
  (`ceqReg_ofPool_iff`, `sat_ofPool_iff`).
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- **The congruence of `≤` for loops under an invariant**, at the machine of threads of a model. -/
theorem poolDaggerLe (T : ThrModel I) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) : PoolDaggerLe T :=
  fun hJ hcs hcs' hc hc' hle _ _ _ hsd hx hm =>
    Pool.Le.dagger hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul (fun _ _ h => hJ h) hcs hcs' hc hc' hle hsd hx hm

/-- **The equality of pools**, as an equality of thread trees at a part: `EqSem.ofPool` at the
congruence for loops, which holds. -/
def EqSem.pool (T : ThrModel I) (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) : EqSem T :=
  EqSem.ofPool T hE hI hW1 hL (poolDaggerLe T hE hI hW1 hL)

variable {T : ThrModel I} (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)

/-- An equation holds of the equality of pools if and only if both sides are valid and their pools
show the same. -/
theorem ceqReg_pool_iff {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
    {P : CAssn T Γ} :
    CEqReg (EqSem.pool T hE hI hW1 hL) L r r' P ↔
      CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAt r r' P :=
  ceqReg_ofPool_iff hE hI hW1 hL (poolDaggerLe T hE hI hW1 hL)

/-- **What the laws ask of pools.**  The equality of pools satisfies the laws if and only if, for
each instance of a law whose two sides are valid, the pools of the two sides show the same at
each part of the precondition. -/
theorem sat_pool_iff {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T} {b : Bool} :
    (EqSem.pool T hE hI hW1 hL).Sat Es 𝓔 Ax b ↔
      ∀ {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ},
        CLaw 𝓔 Ax (fun j => j.Valid Es) b L r r' P → CValidReg L r P → CValidReg L r' P →
        PoolEqAt r r' P :=
  sat_ofPool_iff hE hI hW1 hL (poolDaggerLe T hE hI hW1 hL)

end Ref

end SSA
