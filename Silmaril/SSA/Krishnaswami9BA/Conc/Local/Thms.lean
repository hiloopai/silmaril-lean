module

public import Silmaril.SSA.KrishnaswamiB387.Conc.Local.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqLaw.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.Local

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Local.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

namespace CTm9BA

/-- **The tree of a local term has only actions of the model**, which do not consult the
frame. -/
theorem den_local (hL : ∀ a, I.mach.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W) :
    {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → (t : CTm9BA T Γ ξ l P) → t.Local →
    (γ : I.env Γ) → CSemLocal T l P (t.den γ) :=
  @proof_den_local 𝔸 _ _ S W _ I T hL hW1

/-- The tree of a local region has only actions of the model, which do not consult the frame. -/
theorem den_local_reg (hL : ∀ a, I.mach.LocalAct a) (hW1 : NomSepAlg.W1 𝔸 W) {Γ : Ctx S}
    {ξ : Comp Γ}
    {l : S.LTy} (r : CTm9BA T Γ ξ l .reg) (h : r.Local) (γ : I.env Γ) :
    Machine.Acts (I.Mt.LocalNode T.Fml) (r.den γ) :=
  den_local hL hW1 r h γ

end CTm9BA

end Ref

end SSA
