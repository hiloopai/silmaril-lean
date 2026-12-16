module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EffRo.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EffRo

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffRo.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {Es : EffSemD16 I} {l k : S.LTy}
  {L : LTyRD16 T.parts Γ l}

theorem CEffLab9BA.then_ {M : LTyRD16 T.parts Γ k} {t : CTm9BA T Γ ξ l (.lab k)} (h : CEffLab9BA Es L t M)
    (φ : Fx) : CEffLab9BA Es (L.seq φ) t (M.seq φ) :=
  CEffLab9BA.proof_then_ h φ

variable (hW1 : NomSepAlg.W1 𝔸 W)

include hW1

/-- ro-inv, the safety clause in the partial mode. -/
theorem scPart_roInv : (scPart T).RoInv Es :=
  proof_scPart_roInv hW1

/-- ro-inv, the safety clause in the total mode. -/
theorem scTot_roInv : (scTot T).RoInv Es :=
  proof_scTot_roInv hW1

/-- ro-inv, the effect clause. -/
theorem CEffReg9BA.roInv (hLoc : ∀ a, I.mach.LocalAct a) {P F' F : CAssnD16 T Γ}
    {r : CTm9BA T Γ ξ l .reg} {δ : Fx} (he : CEffReg9BA Es L r P δ) (hro : δ.ro) (φ : Fx) :
    CEffReg9BA Es (((L.and F').star F).seq φ) r ((P.and F').star F) (δ.both φ) :=
  CEffReg9BA.proof_roInv hW1 hLoc he hro φ

end Ref

end SSA
