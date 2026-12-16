module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqAt.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPoolRoCut.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqTEq.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqAt.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

@[expose] public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

/-- At each part of `P`, knowing the names of the environment and of the part, or more, the trees
of the two regions are equal at the type, for the postcondition of `L` with the names of the part
known at the exit, and for the empty postcondition of `stop`. -/
def _root_.SSA.Interpreted.SC.TEqAt (L : LTyR T.parts Γ l) (r r' : CTm T Γ ξ l .reg) (P : CAssn T Γ) : Prop :=
  ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
    I.Mt.TEqRev T.sem (Machine.namesPost (postD L γ q.2)) (fun _ => ∅) D (r.den γ) (r'.den γ) q.1

/-- Equality at a type, at each part of a precondition, is symmetric. -/
theorem _root_.SSA.Interpreted.SC.TEqAt.symm {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (h : TEqAt L r r' P) : TEqAt L r' r P := fun γ q hq D hD hqD => (h γ q hq D hD hqD).symm

/-- The left side of an equality at a type is valid. -/
theorem _root_.SSA.Interpreted.SC.TEqAt.valid_left {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}
    (h : TEqAt L r r' P) : CValidReg L r P := fun γ q hq D hD hqD =>
  (h γ q hq D hD hqD).unfold.safe.conseq (fun _ _ hy => hy.1) fun _ => subset_rfl

/-- The right side of an equality at a type is valid. -/
theorem _root_.SSA.Interpreted.SC.TEqAt.valid_right {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}
    (h : TEqAt L r r' P) : CValidReg L r' P := h.symm.valid_left

end Ref

end SSA.Interpreted
