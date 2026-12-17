module

public import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Std.SoundRunsOrder.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/SoundRunsOrder.lean
   Revision 09a15d4ccecb905ab16935211bb858940ddeeda6.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-pool-runs-law.md. -/

@[expose] public section

namespace SSA.Designated.SC.Std

open SSA.Designated.Ref Nom SepAlg
open SSA.Std (sigD16)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- **The laws at the equality of pools on runs, at the standard model**, from what is not proved
of them: the three laws of `fork` that are left, the three laws by `ro` on the order, the heap
equations, and `observe-discard`.  The other eleven laws of threads and locks and `observe` are
theorems (`SC/Conc/EqPoolRunsLaw.lean`). -/
theorem _root_.SSA.SC.Std.satOrder_std (hF : PoolForkLawsRuns (thr 𝔸) (eff 𝔸))
    (hRo : PoolRoLawsOrder (thr 𝔸) (eff 𝔸))
    (hAx : ∀ {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {s s' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}, ax 𝔸 L s s' P →
      (scRuns (thr 𝔸)).ValidReg L s P → (scRuns (thr 𝔸)).ValidReg L s' P → PoolEqAtRuns s s' P)
    (hOD : ∀ {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k} {A : sigD16.Ty}
      (P : Assn (model 𝔸).toInterpretation (A :: Γ)) {R : CAssn (thr 𝔸) Γ}
      (r : CTm (thr 𝔸) Γ ξ k .reg),
      (scRuns (thr 𝔸)).ValidReg L (.observe A P r.wkG) R → (scRuns (thr 𝔸)).ValidReg L r R →
      PoolEqAtRuns (.observe A P r.wkG) r R) (b : Bool) :
    (poolEqRuns 𝔸).SatOrder (eff 𝔸) (ax 𝔸) b :=
  satOrder_ofPool SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 hF hRo
    (poolInnerLawsRuns SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 not_blocked hAx hOD) b

/-- The same, with the three laws by `ro` on trees (`PoolRoLawsTrees`), and that a region typed in
the total mode at an effect with `ro` ends on the order (`RoEndsTot`). -/
theorem _root_.SSA.SC.Std.satOrder_std_ofTrees (hF : PoolForkLawsRuns (thr 𝔸) (eff 𝔸))
    (hRo : PoolRoLawsTrees (thr 𝔸)) (hEnd : RoEndsTot (thr 𝔸) (eff 𝔸))
    (hAx : ∀ {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k}
      {s s' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}, ax 𝔸 L s s' P →
      (scRuns (thr 𝔸)).ValidReg L s P → (scRuns (thr 𝔸)).ValidReg L s' P → PoolEqAtRuns s s' P)
    (hOD : ∀ {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy} {L : LTyR (thr 𝔸).parts Γ k} {A : sigD16.Ty}
      (P : Assn (model 𝔸).toInterpretation (A :: Γ)) {R : CAssn (thr 𝔸) Γ}
      (r : CTm (thr 𝔸) Γ ξ k .reg),
      (scRuns (thr 𝔸)).ValidReg L (.observe A P r.wkG) R → (scRuns (thr 𝔸)).ValidReg L r R →
      PoolEqAtRuns (.observe A P r.wkG) r R) (b : Bool) :
    (poolEqRuns 𝔸).SatOrder (eff 𝔸) (ax 𝔸) b :=
  _root_.SSA.SC.Std.satOrder_std hF (poolRoLawsOrder hEnd hRo) hAx hOD b

export _root_.SSA.SC.Std (satOrder_std satOrder_std_ofTrees)

end SSA.Designated.SC.Std
