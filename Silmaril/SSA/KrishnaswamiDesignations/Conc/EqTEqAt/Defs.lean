module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqAt.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqAt.lean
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

/-- At each part of `P`, knowing the names of the environment and of the part, or more, the trees
of the two regions are equal at the type, for the postcondition of `L` with the names of the part
known at the exit, and for the empty postcondition of `stop`. -/
def _root_.SSA.Designated.SC.TEqAt (L : LTyR T.parts Γ l) (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    I.Mt.TEqRev T.sem (Machine.namesPost (postD L γ q.2)) (fun _ => ∅) D (r.den γ) (r'.den γ) q.1

/-- Equality at a type, at each part of a precondition, is symmetric. -/
theorem _root_.SSA.Designated.SC.TEqAt.symm {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : TEqAt L r r' P) : TEqAt L r' r P := fun γ q hq D hD hqD => (h γ q hq D hD hqD).symm

/-- The left side of an equality at a type is valid. -/
theorem _root_.SSA.Designated.SC.TEqAt.valid_left {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}
    (h : TEqAt L r r' P) : CValidReg L r P := fun γ q hq D hD hqD =>
  (h γ q hq D hD hqD).unfold.safe.conseq (fun _ _ hy => hy.1) fun _ => subset_rfl

/-- The right side of an equality at a type is valid. -/
theorem _root_.SSA.Designated.SC.TEqAt.valid_right {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}
    (h : TEqAt L r r' P) : CValidReg L r' P := h.symm.valid_left

end Ref

end SSA.Designated
