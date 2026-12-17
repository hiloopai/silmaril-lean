module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolRunsLaw.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.SoundRunsOrder.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundRunsOrder.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open SSA.Vff77e904.Ref (PoolForkLawsRuns PoolRoLawsOrder RoEndsTot satOrder_ofPool poolRoLawsOrder)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Assemble law satisfaction from fork, read-only, heap and observe-discard laws. -/
theorem satOrder_std (hF : PoolForkLawsRuns (thr 𝔸) (eff 𝔸))
    (hRo : PoolRoLawsOrder (thr 𝔸) (eff 𝔸))
    (hAx : ∀ {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {s s' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}, ax 𝔸 L s s' P →
      (scRuns (thr 𝔸)).ValidReg L s P → (scRuns (thr 𝔸)).ValidReg L s' P → PoolEqAtRuns s s' P)
    (hOD : ∀ {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k} {A : sigD16.Ty}
      (P : Assn (model 𝔸).toInterpretation (A :: Γ)) {R : CAssn (thr 𝔸) Γ}
      (r : CTm (thr 𝔸) Γ ξ k .reg),
      (scRuns (thr 𝔸)).ValidReg L (.observe A P r.wkG) R → (scRuns (thr 𝔸)).ValidReg L r R →
      PoolEqAtRuns (.observe A P r.wkG) r R) (b : Bool) :
    Vff77e904.SC.EqSemRuns.SatOrder (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) b :=
  satOrder_ofPool equivariantD16 noInventD16 Heap.w1 localActD16 hF hRo
    (poolInnerLawsRuns equivariantD16 noInventD16 Heap.w1 not_blocked hAx hOD) b

/-- Use read-only tree laws and total read-only ending for the read-only premise. -/
theorem satOrder_std_ofTrees (hF : PoolForkLawsRuns (thr 𝔸) (eff 𝔸))
    (hRo : PoolRoLawsTrees (thr 𝔸)) (hEnd : RoEndsTot (thr 𝔸) (eff 𝔸))
    (hAx : ∀ {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {s s' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}, ax 𝔸 L s s' P →
      (scRuns (thr 𝔸)).ValidReg L s P → (scRuns (thr 𝔸)).ValidReg L s' P → PoolEqAtRuns s s' P)
    (hOD : ∀ {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k} {A : sigD16.Ty}
      (P : Assn (model 𝔸).toInterpretation (A :: Γ)) {R : CAssn (thr 𝔸) Γ}
      (r : CTm (thr 𝔸) Γ ξ k .reg),
      (scRuns (thr 𝔸)).ValidReg L (.observe A P r.wkG) R → (scRuns (thr 𝔸)).ValidReg L r R →
      PoolEqAtRuns (.observe A P r.wkG) r R) (b : Bool) :
    Vff77e904.SC.EqSemRuns.SatOrder (poolEqRuns 𝔸) (eff 𝔸) (ax 𝔸) b :=
  satOrder_std hF (poolRoLawsOrder hEnd hRo) hAx hOD b

end SSA.V2cf150ea.SC.Std
