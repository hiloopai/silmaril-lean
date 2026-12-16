module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolHoles.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolHolesAdequacy.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolHoles.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

variable {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}

theorem PoolEqAt.proof_equivRev (hv : CValidRegRev L r P) (hv' : CValidRegRev L r' P) (h : PoolEqAt r r' P) :
    Pool.Fill.EquivRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  fun _ γo D p _ hγ hp hm => by
    have hD := supp_env_subset hγ
    have s := safeD_univRev (hv γo.1 (p, γo.2) hm D hD hp)
    have s' := safeD_univRev (hv' γo.1 (p, γo.2) hm D hD hp)
    obtain ⟨h1, h2⟩ := h γo.1 (p, γo.2) hm D hD hp
    exact ⟨⟨s, s', h1⟩, ⟨s', s, h2⟩⟩

end Ref

end SSA
