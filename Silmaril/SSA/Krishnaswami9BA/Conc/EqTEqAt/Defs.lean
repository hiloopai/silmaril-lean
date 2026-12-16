module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EqTEqAt.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEq.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.LawAgree.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqPoolRoCut.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqTEqAt.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- At each part of `P`, knowing the names of the environment and of the part, or more, the trees
of the two regions are equal at the type, for the postcondition of `L` with the names of the part
known at the exit, and for the empty postcondition of `stop`. -/
def TEqAt9BA (L : LTyRD16 T.parts Γ l) (r r' : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    I.Mt.TEqRev T.sem (Machine.namesPost (postDD16 L γ q.2)) (fun _ => ∅) D (r.den γ) (r'.den γ) q.1

/-- Equality at a type, at each part of a precondition, is symmetric. -/
theorem TEqAt9BA.symm {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (h : TEqAt9BA L r r' P) : TEqAt9BA L r' r P := fun γ q hq D hD hqD => (h γ q hq D hD hqD).symm

/-- The left side of an equality at a type is valid. -/
theorem TEqAt9BA.valid_left {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (h : TEqAt9BA L r r' P) : CValidReg9BA L r P := fun γ q hq D hD hqD =>
  (h γ q hq D hD hqD).unfold.safe.conseq (fun _ _ hy => hy.1) fun _ => subset_rfl

/-- The right side of an equality at a type is valid. -/
theorem TEqAt9BA.valid_right {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}
    (h : TEqAt9BA L r r' P) : CValidReg9BA L r' P := h.symm.valid_left

end Ref

end SSA
