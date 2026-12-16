module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolHoles.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolHoles.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

variable {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}

theorem PoolEqAt9BA.proof_equiv (hv : CValidReg9BA L r P) (hv' : CValidReg9BA L r' P) (h : PoolEqAt9BA r r' P) :
    Pool.Fill.EquivRev I.Mt T.sem (regTyD16 L P) ∅ (regFill9BA r) (regFill9BA r') :=
  fun _ γo D p _ hγ hp hm => by
    have hD := supp_env_subsetD16 hγ
    have s := safeD_univD16 (hv γo.1 (p, γo.2) hm D hD hp)
    have s' := safeD_univD16 (hv' γo.1 (p, γo.2) hm D hD hp)
    obtain ⟨h1, h2⟩ := h γo.1 (p, γo.2) hm D hD hp
    exact ⟨⟨s, s', h1⟩, ⟨s', s, h2⟩⟩

end Ref

end SSA
