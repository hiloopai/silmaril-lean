module

public import Silmaril.SSA.Krishnaswami.Thread.Prod.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Prod.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] {W₁ W₂ : Type*} [NomSepAlg 𝔸 W₁] [NomSepAlg 𝔸 W₂]

open scoped ProdAlg

variable [Infinite 𝔸]

theorem proof_prodAlg_W1 (h₁ : NomSepAlg.W1 𝔸 W₁) (h₂ : NomSepAlg.W1 𝔸 W₂) :
    NomSepAlg.W1 𝔸 (W₁ × W₂) := by
  rintro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ ⟨r₁, r₂⟩ ⟨hj₁, hj₂⟩
  rw [supp_prod, supp_prod, supp_prod, h₁ _ _ _ hj₁, h₂ _ _ _ hj₂]
  ext x
  simp only [Finset.mem_union]
  tauto

end SSA
