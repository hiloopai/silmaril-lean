module

public import Silmaril.SSA.KrishnaswamiRunOrder.Compatibility.Derivations.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqPoolR.Thms
public import Silmaril.SSA.Refinement.PoolSwitch.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Compatibility.Satisfaction

/-!
# The exact cost of satisfying Neel Krishnaswami's historical table on runs

Silmaril additions for *ssa-v2* §4.14. See `docs/ssa/ssa-v2/krishnaswami-run-order.md`.
-/

public section

namespace SSA.RunOrder.Ref

open Designated Designated.SC Designated.Ref Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W] {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}
  {E : EqSem T} {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T}

/-- Satisfaction of the historical table implies satisfaction of the revised table. -/
theorem satRun_of_sat {b : Bool} (sat : E.Sat Es 𝓔 Ax b) : E.SatRun Es 𝓔 Ax b :=
  fun law => sat law.toHistorical

/-- Neither table has a thread law at the inner flag. -/
theorem satRun_inner_iff : E.SatRun Es 𝓔 Ax false ↔ E.Sat Es 𝓔 Ax false :=
  ⟨fun sat => fun law => sat (CLaw.ofHistoricalInner law), satRun_of_sat⟩

/-- No assumptions on inner laws, thread laws, or blocked actions are needed for this equivalence. -/
theorem historical_sat_poolR_iff
    (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a) :
    (EqSem.poolR T hE hI hW1 hL).Sat Es 𝓔 Ax true ↔
    (EqSem.poolR T hE hI hW1 hL).SatRun Es 𝓔 Ax true ∧ PoolSwitch.ValidSwaps T :=
  Proofs.historical_sat_poolR_iff hE hI hW1 hL

end SSA.RunOrder.Ref
