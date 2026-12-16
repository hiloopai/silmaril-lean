module

public import Silmaril.SSA.Krishnaswami.Ref.Ren.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.RulesStep.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Ren.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

namespace ModelD16

variable (I : ModelD16 𝔸 S W)

/-- The map of environments denoted by a renaming. -/
def renEnv {Δ : Ctx S} : {Γ : Ctx S} → Ren Γ Δ → I.env Δ → I.env Γ
  | [], _, _ => PUnit.unit
  | _ :: _, ρ, δ => (renEnv (fun _ x => ρ (.s x)) δ, I.var (ρ .z) δ)

end ModelD16

end Ref

end SSA
