module

public import Silmaril.SSA.KrishnaswamiForkRuns.Conc.EqPoolRunsFork.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolRunsLaw.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsFork.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

theorem proof_poolForkLawsRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (𝓔 : CEffAlg T) : PoolForkLawsRuns T 𝓔 where
  forkJoin P Q c r hc := V4b3f8f5b.Ref.poolLawRuns_forkJoin hE hW1 P Q c r hc
  forkFirst P Q := fun d r hc hΦ hent hct hv hv' =>
    V4b3f8f5b.Ref.poolLawRuns_forkFirst hE hI hW1 hL hnb P Q d r hc hΦ hent hct.1 hv hv'
  forkPast P Q c := fun r hd hdt hv hv' =>
    V4b3f8f5b.Ref.poolLawRuns_forkPast hE hI hW1 hL hnb P Q c r hd hdt.1 hv hv'

end Ref

end SSA.Vff77e904
