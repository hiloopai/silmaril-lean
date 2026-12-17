module

public import Silmaril.SSA.KrishnaswamiForkRuns.Conc.EqPoolRunsFork.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EqPoolRunsLaw.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.EqPoolRunsFork

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolRunsFork.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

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

/-- **The three laws of `fork` with their premises on runs hold**: `PoolForkLawsRuns T 𝓔`, at a
model whose machine is equivariant, invents no name, has only actions that do not consult the
frame and none that is blocked, with (W1).  `fork-join` asks the first and the last only. -/
theorem poolForkLawsRuns (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    (hnb : ∀ a w, I.mach.step a w ≠ some ∅) (𝓔 : CEffAlg T) : PoolForkLawsRuns T 𝓔 :=
  proof_poolForkLawsRuns hE hI hW1 hL hnb 𝓔

end Ref

end SSA.Vff77e904
