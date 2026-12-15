module

public import Silmaril.SSA.Krishnaswami.Conc.Ren.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.Ren

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Ren.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

namespace CTm

/-- The denotation of a renamed term. -/
theorem den_ren : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : CTm T Γ l P) →
    (ρ : Ren Γ Δ) → (δ : I.env Δ) → (t.ren ρ).den δ = t.den (I.renEnv ρ δ) :=
  @proof_den_ren 𝔸 _ _ S W _ I T

theorem den_wk {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : CTm T Γ l P) (γ : I.env Γ)
    (a : I.ty A) : (t.wk (A := A)).den ((γ, a) : I.env (A :: Γ)) = t.den γ := by
  rw [wk, den_ren, I.renEnv_wk]

end CTm

end Ref

end SSA
