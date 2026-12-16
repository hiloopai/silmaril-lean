module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Ren.Part1.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Ref.Ren.Part2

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

variable {I : Interpretation 𝔸 𝒟 W}

namespace RTm

variable {I : Model 𝔸 𝒟 W}

/-- The denotation of a renamed term. -/
theorem den_ren : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : RTm I♭ Γ l P) →
    (ρ : Ren Γ Δ) → (δ : I.env Δ) → (t.ren ρ).den δ = t.den (I.renEnv ρ δ) :=
  @proof_den_ren 𝔸 _ _ S 𝒟 W _ I

theorem den_wk {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : RTm I♭ Γ l P) (γ : I.env Γ)
    (a : I.ty A) : (t.wk (A := A)).den ((γ, a) : I.env (A :: Γ)) = t.den γ :=
  proof_den_wk t γ a

end RTm

variable {I : Model 𝔸 𝒟 W}

section Ex

variable (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hI hW1

variable {Γ : Ctx S} {m : Mode} {ε : Fx} {l k : S.LTy} {L : LTyR I♭ Γ l} {A : S.Ty}

/-- The rule `∃` for a region. -/
theorem ValidReg.ex {r : RTm I♭ Γ l .reg} {P : Assn I♭ (A :: Γ)}
    (h : ValidReg m L.wk r.wk P ε) : ValidReg m L r P.ex ε :=
  ValidReg.proof_ex hI hW1 h

/-- The rule `∃` for a label term.  The effects of `M` do not depend on the ghost. -/
theorem ValidLab.ex {t : RTm I♭ Γ l (.lab k)} {M : LTyR I♭ (A :: Γ) k}
    (h : ValidLab m L.wk t.wk M) : ValidLab m L t M.ex :=
  ValidLab.proof_ex hI hW1 h

end Ex

end Ref

end SSA.Designated
