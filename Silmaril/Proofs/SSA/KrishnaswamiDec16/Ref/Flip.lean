module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Flip.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Flip.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

variable {S : Sig}

namespace Sig.Flip

variable (F : S.Flip)

theorem proof_scrut_subst {Γ Δ : Ctx S} (σ : Subst Γ Δ) :
    (F.scrut (Γ := Γ)).subst σ.lift = F.scrut := by
  have e : (Tm.var Var.z : Tm S .pure (S.etrg F.op :: Γ) _).subst σ.lift = .var .z :=
    Tm.up_pure _
  rw [scrut, Tm.subst_castTy, e]
  rfl

end Sig.Flip

end SSA
