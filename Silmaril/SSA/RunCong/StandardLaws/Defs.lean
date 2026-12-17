module

public import Silmaril.SSA.KrishnaswamiFixUnifRuns.Thread.PoolValidStart.Thms
public import Silmaril.SSA.RunCong.Choice.Thms

/-!
Neel Krishnaswami, *ssa-v2*, SC pool laws on runs. Independent Silmaril
extension, 17 December 2026. See the standard laws on runs guide.
-/

@[expose] public section

namespace SSA.Designated.SC

open SSA.Ref SSA.Designated.Ref Nom
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {I : Model 𝔸 𝒟 W}
  {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S}

/-- Restrict a precondition to parts admitting a one-thread pool. Existence
of a start is independent of the result type and the initial reservation. -/
def fitting (P : CAssn T Γ) : CAssn T Γ where
  sat γ := {q | q ∈ P.sat γ ∧ Pool.HasStart I.sig PUnit T.sem ∅ q.1}
  smul_mem π γ q h := ⟨P.smul_mem π γ q h.1, h.2.smul T.sem_smul π⟩

end SSA.Designated.SC
