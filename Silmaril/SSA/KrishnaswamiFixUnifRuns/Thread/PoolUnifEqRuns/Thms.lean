module

public import Silmaril.SSA.KrishnaswamiUnifRuns.Thread.PoolUnifRuns.Thms
public import Silmaril.SSA.KrishnaswamiLoopRuns.Conc.EqPoolRuns.Thms
public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Conc.EqUnifRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiFixUnifRuns.Thread.PoolUnifEqRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnifEqRuns.lean
   Revision 952a19cc2f180390b1094bccffd6788e76e9a6da.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-fix-unif-runs.md. -/

@[expose] public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

/-- **The equality of pools on runs, with the triples on runs, has what `fix-unif` asks, for the maps
that keep the names of the states of the invariant.** -/
theorem _root_.SSA.SC.EqSemRuns.pool_unifN (T : ThrModel I.toInterpretation 𝒩)
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    (EqSemRuns.pool T hE hI hW1 hL).UnifN :=
  FixUnifProofs.pool_unifN T hE hI hW1 hL

section Rules

variable {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

variable (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
include hE hW1

/-- **The rule `fix-unif` holds of the equality of pools on runs, with the triples on runs**, for a
pure `h` that keeps the names of `M`. -/
theorem _root_.SSA.SC.CEqLabRuns.fixUnif_pool (hI : I.mach.NoInvent)
    (hL : ∀ a, I.mach.LocalAct a)
    {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m}
    {M' : LTyR T.parts Γ m'} {s : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
    {t : CTm T Γ ξ (.prod k m) (.lab m)} {t' : CTm T Γ ξ (.prod k m') (.lab m')} (hp : h.Pure)
    (hk : h.KeepsNames M) (hs : (scRuns T).ValidLab L s K)
    (ht : (scRuns T).ValidLab (.prod K M) t M)
    (ht' : (scRuns T).ValidLab (.prod K M') t' M') (hh : (scRuns T).ValidLab M' h M)
    (he : CEqLabRuns (EqSemRuns.pool T hE hI hW1 hL) (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    CEqLabRuns (EqSemRuns.pool T hE hI hW1 hL) L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLabRuns.fixUnifN hW1 (_root_.SSA.SC.EqSemRuns.pool_unifN T hE hI hW1 hL) hp hk hs ht ht' hh he

end Rules

end SSA.Designated.Ref

namespace SSA.Designated.SC.EqSemRuns
export _root_.SSA.SC.EqSemRuns (pool_unifN)
end SSA.Designated.SC.EqSemRuns

namespace SSA.Designated.SC.CEqLabRuns
export _root_.SSA.SC.CEqLabRuns (fixUnif_pool)
end SSA.Designated.SC.CEqLabRuns
