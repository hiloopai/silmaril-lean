module

public import Silmaril.SSA.Krishnaswami.Ref.RulesStep.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Ren.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Renaming (lab-assertions-theory.md 2.5 (a), for renamings)

* `Model.renEnv ρ`: the map of environments denoted by a renaming; `Model.env_ext`.
* `Model.val_ren`: `⟦v[ρ]⟧_δ = ⟦v⟧_(ρ δ)`.
* `Assn.ren`, `RTm.ren`: renaming of assertions and of terms; `RTm.den_ren`.
* `RTm.wk`, `den_wk`.
* `ValidReg.ex`, `ValidLab.ex`: the rule `∃`.  Uses 4.2 (e).
-/

@[expose] public section

namespace SSA

open Nom

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

namespace Model

variable (I : Model 𝔸 S W)

/-- The map of environments denoted by a renaming. -/
def renEnv {Δ : Ctx S} : {Γ : Ctx S} → Ren Γ Δ → I.env Δ → I.env Γ
  | [], _, _ => PUnit.unit
  | _ :: _, ρ, δ => (renEnv (fun _ x => ρ (.s x)) δ, I.var (ρ .z) δ)

end Model

end Ref

end SSA
