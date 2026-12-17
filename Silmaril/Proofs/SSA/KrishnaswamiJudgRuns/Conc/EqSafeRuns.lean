module

public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqSafeRuns.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSafeRuns.lean
   Revision 49fd2e6a887431e970d0ac7d1bf321a7ff42da72.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-judg-runs.md. -/

public section

namespace SSA.Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

variable {T : ThrModel I.toInterpretation 𝒩} {𝓔 : CEffAlg T} {Ax : CAx T}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

theorem JudgRunsProofs.EqSemRuns.ofValid_unif : (EqSemRuns.ofValid T hE hI hW1 hL).Unif := by
  intro X Y Z _ _ _ Q₀ J₀ J₀' sc c c' τ _ _ _ hc hc' hτ hJ _ hs hs' _ D x p hsc hx hm
  have hτx : Supports (↑D : Set 𝔸) (Tree.ret (τ x) : T.Tr Z) :=
    Tree.supports_ret_iff.2 fun π hπ => by
      rw [hτ π (fun a ha => hπ a (hsc ha)), Tree.supports_ret_iff.1 hx π hπ]
  refine ⟨Pool.ValidRuns.dagger hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul (fun _ _ h => monotone_namesPost Q₀ h) hc hs hsc hx hm,
    ?_⟩
  by_cases hst : Pool.HasStart I.sig Y T.sem D p
  · exact Pool.ValidRuns.dagger hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul (fun _ _ h => monotone_namesPost Q₀ h) hc' hs' hsc hτx
      ⟨hJ _ _ hm.1 hst.cast.any, hm.2⟩
  · exact Pool.ValidRuns.of_not_hasStart hst (supports_dagger_of hc' hsc hτx)

end SSA.Designated.Ref
