module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.EffValid.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Valid.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffValid.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ}

variable (Es : EffSemD16 I)

/-- The effect clause of `Γ | k : L ⊨ r : P ! δ`. -/
def CEffReg9BA {l : S.LTy} (L : LTyRD16 T.parts Γ l) (r : CTm9BA T Γ ξ l .reg) (P : CAssnD16 T Γ) (δ : Fx) :
    Prop :=
  ∀ π : Pred, δ.has π → ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D →
    supp q.1 ⊆ D → EffAtD16 Es π L γ D (r.den γ) q

/-- The effect clause of `Γ | k : L ⊨ t : M`: at each exit of `M`, with the effect of the exit. -/
def CEffLab9BA {l k : S.LTy} (L : LTyRD16 T.parts Γ l) (t : CTm9BA T Γ ξ l (.lab k))
    (M : LTyRD16 T.parts Γ k) : Prop :=
  ∀ (π : Pred) (γ : I.env Γ) (e : I.lab k), (M.fx e).has π → ∀ q ∈ M.at γ e, ∀ D : Finset 𝔸,
    supp γ ∪ supp e ⊆ D → supp q.1 ⊆ D → EffAtD16 Es π L γ D (t.den γ e) q

end Ref

end SSA
