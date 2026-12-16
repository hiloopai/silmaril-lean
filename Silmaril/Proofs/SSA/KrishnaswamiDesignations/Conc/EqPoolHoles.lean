module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolHoles.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolHoles.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

variable {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

theorem _root_.SSA.Designated.SC.PoolEqAt.proof_equiv (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : PoolEqAt r r' P) :
    Pool.Fill.EquivRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  fun _ γo D p _ hγ hp hm => by
    have hD := supp_env_subset hγ
    have s := safeD_univ (hv γo.1 (p, γo.2) hm D hD hp)
    have s' := safeD_univ (hv' γo.1 (p, γo.2) hm D hD hp)
    obtain ⟨h1, h2⟩ := h γo.1 (p, γo.2) hm D hD hp
    exact ⟨⟨s, s', h1⟩, ⟨s', s, h2⟩⟩

end Ref

end SSA.Designated
