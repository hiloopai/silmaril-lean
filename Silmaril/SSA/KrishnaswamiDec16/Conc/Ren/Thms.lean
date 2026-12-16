module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.Ren.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.Ren

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Ren.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

namespace CTmD16

/-- The denotation of a renamed term. -/
theorem den_ren : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : CTmD16 T Γ l P) →
    (ρ : Ren Γ Δ) → (δ : I.env Δ) → (t.ren ρ).den δ = t.den (I.renEnv ρ δ) :=
  @proof_den_ren 𝔸 _ _ S W _ I T

theorem den_wk {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : CTmD16 T Γ l P) (γ : I.env Γ)
    (a : I.ty A) : (t.wk (A := A)).den ((γ, a) : I.env (A :: Γ)) = t.den γ := by
  rw [wk, den_ren, I.renEnv_wk]

end CTmD16

end Ref

end SSA
