module

public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPoolHoles.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolHoles.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

variable {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

theorem _root_.SSA.Interpreted.SC.PoolEqAt.proof_equiv (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : PoolEqAt r r' P) :
    Pool.Fill.EquivRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  fun _ γo D p _ hγ hp hm => by
    have hD := supp_env_subset hγ
    have s := safeD_univ (hv γo.1 (p, γo.2) hm D hD hp)
    have s' := safeD_univ (hv' γo.1 (p, γo.2) hm D hD hp)
    obtain ⟨h1, h2⟩ := h γo.1 (p, γo.2) hm D hD hp
    exact ⟨⟨s, s', h1⟩, ⟨s', s, h2⟩⟩

end Ref

end SSA.Interpreted
