module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqPool.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPool.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I}

/-! ## What the laws ask of pools -/

/-- At each part of `P`, knowing the names of the environment and of the part, or more, the pools
of the two regions show the same. -/
def PoolEqAt9BA {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (r r' : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) :
    Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    Pool.ShowsLe I.Mt T.sem D (r.den γ) (r'.den γ) q.1 ∧
      Pool.ShowsLe I.Mt T.sem D (r'.den γ) (r.den γ) q.1

end Ref

end SSA
