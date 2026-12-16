module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Marks.Part1.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.Marks.Part2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Marks.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

noncomputable section

namespace SSA

variable {S : Sig}

section OfAll

variable {Γ Δ : Ctx S} {A B : S.Ty} {ε : Eff}

theorem Tm.ofAll_subst (v : Tm S ε Γ A) (σ : Subst Γ Δ) :
    Tm.ofAll (v.subst σ) = (Tm.ofAll v).subst (MSubst.ofAll σ).val :=
  Tm.proof_ofAll_subst v σ

theorem MSubst.ofAll_lift (σ : Subst Γ Δ) :
    (MSubst.ofAll σ).liftC (A := A) = MSubst.ofAll σ.lift :=
  MSubst.proof_ofAll_lift σ

theorem MSubst.ofAll_cons (σ : Subst Γ Δ) (v : Tm S .pure Δ A) :
    MSubst.ofAll (σ.cons v) = (MSubst.ofAll σ).consC (Tm.ofAll v) :=
  MSubst.proof_ofAll_cons σ v

theorem MSubst.ofAll_pair :
    MSubst.ofAll (Subst.pair (Γ := Γ) (A := A) (B := B)) = MSubst.pair (c := Comp.all9BA Γ) :=
  MSubst.proof_ofAll_pair

end OfAll

end SSA
