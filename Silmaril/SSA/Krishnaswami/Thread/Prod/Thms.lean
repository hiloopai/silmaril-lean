module

public import Silmaril.SSA.Krishnaswami.Thread.Prod.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.Prod

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Prod.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] {W₁ W₂ : Type*} [NomSepAlg 𝔸 W₁] [NomSepAlg 𝔸 W₂]

open scoped ProdAlg

variable [Infinite 𝔸]

/-- (W1) for the product. -/
theorem prodAlg_W1 (h₁ : NomSepAlg.W1 𝔸 W₁) (h₂ : NomSepAlg.W1 𝔸 W₂) :
    NomSepAlg.W1 𝔸 (W₁ × W₂) :=
  proof_prodAlg_W1 h₁ h₂

end SSA
