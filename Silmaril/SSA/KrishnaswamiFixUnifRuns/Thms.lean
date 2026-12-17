module

public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolUnifEqRuns.Thms

/-!
# Name-preserving loop uniformity on valid SC runs

Neel Krishnaswami, *ssa-v2*, revision `49fd2e6a887431e970d0ac7d1bf321a7ff42da72`.
The original `SSA.SC` rules are accompanied by `SSA.Ref.supports_dagger_of`.
The following Silmaril bridge (17 December 2026) uses the concrete pool relation.
See `docs/ssa/ssa-v2/comparisons/krishnaswami-fix-unif-runs.md`.
-/

public section

namespace SSA.Designated.SC

open Nom SepAlg SSA.Designated.Ref
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

/-- Change the feedback state of a loop in the concrete pool judgment.
The commuting equation and conclusion use the same relation as `CEqLabRuns.fixUnif_pool`. -/
theorem PoolRelRuns.Lab.fixUnifN
    (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    (hI : I.mach.NoInvent) (hL : ∀ a, I.mach.LocalAct a)
    {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k}
    {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ m'}
    {s : CTm T Γ ξ l (.lab k)} {h : CTm T Γ ξ m' (.lab m)}
    {t : CTm T Γ ξ (.prod k m) (.lab m)} {t' : CTm T Γ ξ (.prod k m') (.lab m')}
    (hp : h.Pure) (hk : h.KeepsNames M)
    (hs : (scRuns T).ValidLab L s K)
    (ht : (scRuns T).ValidLab (.prod K M) t M)
    (ht' : (scRuns T).ValidLab (.prod K M') t' M')
    (hh : (scRuns T).ValidLab M' h M)
    (he : PoolRelRuns.Lab (.prod K M')
      (t.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst t') M) :
    PoolRelRuns.Lab L (.fix s t) (h.ssubst (.fix s t')) M :=
  CEqLabRuns.fixUnif_pool hE hW1 hI hL hp hk hs ht ht' hh he

end SSA.Designated.SC

namespace SSA.SC.PoolRelRuns.Lab
export _root_.SSA.Designated.SC.PoolRelRuns.Lab (fixUnifN)
end SSA.SC.PoolRelRuns.Lab
