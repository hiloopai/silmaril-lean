module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Ren.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.RulesStep.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Ren.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]

namespace Interpretation

variable (I : Interpretation 𝔸 𝒟 W)

/-- The map of environments denoted by a renaming. -/
def renEnv {Δ : Ctx S} : {Γ : Ctx S} → Ren Γ Δ → I.env Δ → I.env Γ
  | [], _, _ => PUnit.unit
  | _ :: _, ρ, δ => (renEnv (fun _ x => ρ (.s x)) δ, I.var (ρ .z) δ)

end Interpretation

end Ref

end SSA.Designated
