module

public import Silmaril.SSA.Krishnaswami9BA.Conc.LePool.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqDetLe.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolLoopCong7.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LePool.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {r r' r'' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

/-- **`r` is below `r'` as pools, at `P`**: at each part of `P`, knowing the names of the
environment and of the part, or more, what the pool of `r` shows, the pool of `r'` shows. -/
def _root_.SSA.Designated.SC.PoolLeAt (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    Pool.ShowsLe I.Mt T.sem D (r.den γ) (r'.den γ) q.1

end Ref

end SSA.Designated
