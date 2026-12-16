module

public import Silmaril.SSA.KrishnaswamiGuarded.Ref.Axiom.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Axiom.lean
   Revision 899e2461a94d6d3108c5cbcc73d59fafacb5d69e. See docs/ssa/ssa-v2/krishnaswami-guarded.md. -/

public section

namespace SSA.Guarded

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 S W} {Γ Δ : Ctx S} {l : S.LTy}

theorem LTyR.proof_post_substS (L : LTyR I Γ l) (σ : Subst Γ Δ) (δ : I.env Δ) :
    (L.substS σ).post δ = L.post (I.substEnv σ δ) := by
  ext q
  show q.2 ∈ (L.map _ _).at δ q.1 ↔ _
  rw [LTyR.at_map]
  rfl

end Ref

end SSA.Guarded
