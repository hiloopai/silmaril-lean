module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaDerived.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaRen.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaDerived.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l}

/-- `spawn[P, E] (k'. c); r`, for a formula `E` for `emp`: the child is detached at once. -/
noncomputable def CTm.spawn (P E : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg) (r : CTm T Γ ξ l .reg) :
    CTm T Γ ξ l .reg :=
  .fork P E c (.detach (.var .z) r.wk)

/-- `par[P₁, Q₁] (k₁. r₁) (k₂. r₂); r`: the second thread runs in the parent, and joins the first
at its exit. -/
noncomputable def CTm.par (P₁ Q₁ : FmlIn T Γ) (r₁ r₂ : CTm T Γ ξ (.arr .unit) .reg) (r : CTm T Γ ξ l .reg) :
    CTm T Γ ξ l .reg :=
  .fork P₁ Q₁ r₁ (.slet (.lam (CTm.join (.var .z) r.wk).wk) r₂.wk)

/-- The body of the exit of the second thread of `par` is `join a; r`, weakened twice. -/
theorem CTm.par_eq (P₁ Q₁ : FmlIn T Γ) (r₁ r₂ : CTm T Γ ξ (.arr .unit) .reg) (r : CTm T Γ ξ l .reg)
    :
    CTm.par P₁ Q₁ r₁ r₂ r =
      .fork P₁ Q₁ r₁ (.slet (.lam (.join (.var (.s .z)) r.wk.wk)) r₂.wk) := rfl

end Ref

end SSA.Designated
