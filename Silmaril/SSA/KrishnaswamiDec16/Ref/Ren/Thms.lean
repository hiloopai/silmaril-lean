module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Ren.Part1.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.Ren.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Ren.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

variable {I : ModelD16 𝔸 S W}

namespace RTmD16

/-- The denotation of a renamed term. -/
theorem den_ren : {Γ Δ : Ctx S} → {l : S.LTy} → {P : S.CTy} → (t : RTmD16 I Γ l P) →
    (ρ : Ren Γ Δ) → (δ : I.env Δ) → (t.ren ρ).den δ = t.den (I.renEnv ρ δ) :=
  @proof_den_ren 𝔸 _ _ S W _ I

theorem den_wk {Γ : Ctx S} {l : S.LTy} {P : S.CTy} {A : S.Ty} (t : RTmD16 I Γ l P) (γ : I.env Γ)
    (a : I.ty A) : (t.wk (A := A)).den ((γ, a) : I.env (A :: Γ)) = t.den γ :=
  proof_den_wk t γ a

end RTmD16

section Ex

variable (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hI hW1

variable {Γ : Ctx S} {m : Mode} {ε : Fx} {l k : S.LTy} {L : LTyRD16 I Γ l} {A : S.Ty}

/-- The rule `∃` for a region. -/
theorem ValidRegD16.ex {r : RTmD16 I Γ l .reg} {P : AssnD16 I (A :: Γ)}
    (h : ValidRegD16 m L.wk r.wk P ε) : ValidRegD16 m L r P.ex ε :=
  ValidRegD16.proof_ex hI hW1 h

/-- The rule `∃` for a label term.  The effects of `M` do not depend on the ghost. -/
theorem ValidLabD16.ex {t : RTmD16 I Γ l (.lab k)} {M : LTyRD16 I (A :: Γ) k}
    (h : ValidLabD16 m L.wk t.wk M) : ValidLabD16 m L t M.ex :=
  ValidLabD16.proof_ex hI hW1 h

end Ex

end Ref

end SSA
