module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPoolHoles.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolHoles.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l : S.LTy}

variable {L : LTyRD16 T.parts Γ l} {r r' : CTmD16 T Γ l .reg} {P : CAssnD16 T Γ}

theorem PoolEqAtD16.proof_equiv (hv : CValidRegD16 L r P) (hv' : CValidRegD16 L r' P) (h : PoolEqAtD16 r r' P) :
    Pool.Fill.EquivRev I.Mt T.sem (regTyD16 L P) ∅ (regFillD16 r) (regFillD16 r') :=
  fun _ γo D p _ hγ hp hm => by
    have hD := supp_env_subsetD16 hγ
    have s := safeD_univD16 (hv γo.1 (p, γo.2) hm D hD hp)
    have s' := safeD_univD16 (hv' γo.1 (p, γo.2) hm D hD hp)
    obtain ⟨h1, h2⟩ := h γo.1 (p, γo.2) hm D hD hp
    exact ⟨⟨s, s', h1⟩, ⟨s', s, h2⟩⟩

end Ref

end SSA
