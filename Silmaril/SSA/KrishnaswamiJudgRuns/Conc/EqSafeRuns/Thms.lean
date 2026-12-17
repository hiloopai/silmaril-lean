module

public import Silmaril.SSA.KrishnaswamiJudgRuns.Conc.EqSafeRuns.Defs
import Silmaril.Proofs.SSA.KrishnaswamiJudgRuns.Conc.EqSafeRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqSafeRuns.lean
   Revision 49fd2e6a887431e970d0ac7d1bf321a7ff42da72.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-judg-runs.md. -/

@[expose] public section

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

/-- The coarsest equality on runs satisfies every law: the two sides of a law are compared only
where both are valid on runs. -/
theorem _root_.SSA.SC.EqSemRuns.ofValid_sat (Es : EffSem I) (b : Bool) :
    (EqSemRuns.ofValid T hE hI hW1 hL).Sat Es 𝓔 Ax b :=
  fun _ h h' γ q hq D hD hqD =>
    ⟨Pool.ValidRuns.names hW1 (h γ q hq D hD hqD), Pool.ValidRuns.names hW1 (h' γ q hq D hD hqD)⟩

/-- "Both sides are valid on runs" has what the rule `det` asks: both sides are typed. -/
theorem _root_.SSA.SC.EqSemRuns.ofValid_detSound (Es : EffSem I) :
    (EqSemRuns.ofValid T hE hI hW1 hL).DetSound Es :=
  fun hv _ _ _ _ _ _ h γ q hq D hD hqD =>
    ⟨Pool.ValidRuns.names hW1 (hv γ q hq D hD hqD), (h γ q hq D hD hqD).2⟩

/-- "Both sides are valid on runs" has what the rule `fix-unif` asks: each loop is valid on runs
from its invariant; the entry of the second is in its invariant if the part has a start, and at a
part with no start every tree is valid. -/
theorem _root_.SSA.SC.EqSemRuns.ofValid_unif : (EqSemRuns.ofValid T hE hI hW1 hL).Unif :=
  JudgRunsProofs.EqSemRuns.ofValid_unif hE hI hW1 hL

end SSA.Designated.Ref

namespace SSA.Designated.SC.EqSemRuns
export _root_.SSA.SC.EqSemRuns (ofValid_sat ofValid_detSound ofValid_unif)
end SSA.Designated.SC.EqSemRuns
