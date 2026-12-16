module

public import Silmaril.SSA.Krishnaswami.Ref.Axiom.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Axiom.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ Δ : Ctx S} {l : S.LTy}

theorem LTyR.proof_post_substS (L : LTyR I Γ l) (σ : Subst Γ Δ) (δ : I.env Δ) :
    (L.substS σ).post δ = L.post (I.substEnv σ δ) := by
  ext q
  show q.2 ∈ (L.map _ _).at δ q.1 ↔ _
  rw [LTyR.at_map]
  rfl

end Ref

end SSA
