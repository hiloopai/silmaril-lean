module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Axiom.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Axiom.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ Δ : Ctx S} {l : S.LTy}

theorem LTyRD16.proof_post_substS (L : LTyRD16 I Γ l) (σ : Subst Γ Δ) (δ : I.env Δ) :
    (L.substS σ).post δ = L.post (I.substEnv σ δ) := by
  ext q
  show q.2 ∈ (L.map _ _).at δ q.1 ↔ _
  rw [LTyRD16.at_map]
  rfl

end Ref

end SSA
