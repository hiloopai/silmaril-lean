module

public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Std.SoundRunsOrder.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Historical.Discard.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundRunsOrder.lean
   Revision 3e4adae77e3afa317270ccc6437a6a327a5cf402.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-pool-runs-law.md. -/

@[expose] public section

namespace SSA.Designated.SC.Std

open SSA.Designated.Ref Nom SepAlg
open SSA.Std (sigD16)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Historical conditional rule using the superseded discard field. -/
theorem _root_.SSA.V3e4adae.SC.Std.satOrder_std_ofTrees (hF : PoolForkLawsRuns (thr 𝔸) (eff 𝔸))
    (hRo : SSA.V3e4adae.Ref.PoolRoLawsTrees (thr 𝔸))
    (hAx : ∀ {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {s s' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}, ax 𝔸 L s s' P →
      (scRuns (thr 𝔸)).ValidReg L s P → (scRuns (thr 𝔸)).ValidReg L s' P → PoolEqAtRuns s s' P)
    (hOD : ∀ {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k} {A : sigD16.Ty}
      (P : Assn (model 𝔸).toInterpretation (A :: Γ)) {R : CAssn (thr 𝔸) Γ}
      (r : CTm (thr 𝔸) Γ ξ k .reg),
      (scRuns (thr 𝔸)).ValidReg L (.observe A P r.wkG) R → (scRuns (thr 𝔸)).ValidReg L r R →
      PoolEqAtRuns (.observe A P r.wkG) r R) (b : Bool) :
    (poolEqRuns 𝔸).SatOrder (eff 𝔸) (ax 𝔸) b :=
  satOrder_std hF (SSA.V3e4adae.Ref.poolRoLawsOrder SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 hRo)
    hAx hOD b

end SSA.Designated.SC.Std
