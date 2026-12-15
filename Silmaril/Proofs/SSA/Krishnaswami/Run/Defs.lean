module

public import Silmaril.SSA.Krishnaswami.Run.Defs.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Defs.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

open scoped Pointwise

theorem NomSepAlg.proof_smul_emp {𝔸 : Type*} {W : Type*} [NomSepAlg 𝔸 W] (π : FinPerm 𝔸) :
    π • (SepAlg.emp : W) = SepAlg.emp := by
  have h1 : SepAlg.Join (SepAlg.emp : W) (π • SepAlg.emp) SepAlg.emp := by
    have := NomSepAlg.join_smul π (SepAlg.join_emp (π⁻¹ • (SepAlg.emp : W)))
    rwa [smul_inv_smul] at this
  have h2 : SepAlg.Join (SepAlg.emp : W) (π • SepAlg.emp) (π • SepAlg.emp) :=
    SepAlg.join_comm (SepAlg.join_emp _)
  exact SepAlg.join_func h2 h1

end SSA
