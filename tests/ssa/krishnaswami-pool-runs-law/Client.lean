module

import Silmaril.SSA.KrishnaswamiPoolRunsLaw.Std.SoundRunsOrder.Thms

/-! Clients of Neel Krishnaswami's corrected assembly. No historical API is imported. -/

namespace SSA.Designated.Ref

open SSA.Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model 𝔸 B W}
  {T : ThrModel I.toInterpretation N} {𝓔 : CEffAlg T} {Ax : CAx T}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

-- Joining two handles in either order needs only run validity at the endpoints.
example {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {P : CAssn T Γ} {v w : Tm S .pure ξ.ctx (.base T.tid)} {r : CTm T Γ ξ l .reg}
    (hv : (scRuns T).ValidReg L (.join v (.join w r)) P)
    (hw : (scRuns T).ValidReg L (.join w (.join v r)) P) :
    CEqRegRuns (EqSemRuns.pool T hE hI hW hL) L (.join v (.join w r)) (.join w (.join v r)) P :=
  (ceqRegRuns_pool_iff hE hI hW hL).2 ⟨hv, hw, poolEqAtRuns_of hv hw fun γ => by
    simpa only [CTm.den_join] using
      poolLawRuns_joinJoin hE hW (T.tidN.nm (I.val v.lg γ)) (T.tidN.nm (I.val w.lg γ)) (r.den γ)⟩

-- The corrected field accepts a return witness with its refinement proof.
example {X Y : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    {c : T.Tr X} {r : T.Tr Y} (h : PoolRoLawsTrees T) (hp : supp p ⊆ D)
    (hc : Supports (↑D : Set 𝔸) c) (e : X) (hle : Pool.LeRet I.Mt T.sem D c (Tree.ret e) p)
    (hv : Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind c fun _ => r) p)
    (hr : Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D r p) :
    Pool.EquivRet I.Mt T.sem D (Tree.bind c fun _ => r) r p :=
  h.discard hp hc ⟨e, hle⟩ hv hr

-- The region-level end premise supplies the return witness at parts with a start.
example (hf : PoolForkLawsRuns T 𝓔) (ht : PoolRoLawsTrees T) (he : RoEndsTot T 𝓔)
    (hi : PoolInnerLawsRuns T Ax) (b : Bool) :
    (EqSemRuns.pool T hE hI hW hL).SatOrder 𝓔 Ax b :=
  satOrder_ofPool hE hI hW hL hf (poolRoLawsOrder he ht) hi b

end SSA.Designated.Ref

namespace SSA.Designated.SC.Std

open SSA.Designated.Ref

-- Supply the enabled-law premise of CDerOn.soundOrder_std for either rule flag.
example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {R : Bool → SSA.Ref.CRuleD16 → Prop}
    (hf : PoolForkLawsRuns (thr 𝔸) (eff 𝔸)) (ht : PoolRoLawsTrees (thr 𝔸))
    (he : RoEndsTot (thr 𝔸) (eff 𝔸)) (hi : PoolInnerLawsRuns (thr 𝔸) (ax 𝔸)) :
    ∀ b, R b .law → (poolEqRuns 𝔸).SatOrder (eff 𝔸) (ax 𝔸) b :=
  fun b _ => satOrder_std_ofTrees hf ht he hi.ax hi.observeDiscard b

end SSA.Designated.SC.Std
