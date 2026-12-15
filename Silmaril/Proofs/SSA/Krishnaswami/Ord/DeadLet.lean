module

public import Silmaril.SSA.Krishnaswami.Ord.RegRel.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/DeadLet.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Rgn

variable {Γ L : Ctx S} {A B : S.Ty}

theorem proof_letpair_dead (e : Tm S .pure Γ (.prod A B)) (r : Rgn S Γ L) :
    Eqv (letpair e (r.ren (Ren.wk.comp Ren.wk))) r := by
  have h := C_pure e (LTm.letpair (.var .z)
    ((r.ren (Ren.wk.comp Ren.wk)).tr.ren (Ren.wk (A := .prod A B)).lift.lift))
  refine LEqv.trans h ?_
  have h₁ : (LTm.letpair (.var .z)
      ((r.ren (Ren.wk.comp Ren.wk)).tr.ren (Ren.wk (A := .prod A B)).lift.lift)).subst₁ e =
      LTm.letpair e ((r.tr.wk (B := .prod A B)).subst Subst.pair) := by
    simp only [tr_ren, LTm.subst₁, LTm.subst, LTm.wk, LTm.ren_ren, LTm.subst_ren, Tm.subst]
    congr 1
    exact Tm.up_pure e
  rw [h₁]
  exact (LEqv.letpair_eta e r.tr.wk).trans (.of_eq (LTm.subst₁_wk r.tr e))

end Rgn

end SSA
