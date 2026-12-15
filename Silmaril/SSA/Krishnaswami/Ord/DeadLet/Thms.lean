module

public import Silmaril.SSA.Krishnaswami.Ord.RegRel.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Ord.DeadLet

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ord/DeadLet.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Dead lets (for ssa.md §4.4, (DC3))

The equations on regions behind (DC3): a let of a pure expression whose variable is not used can
be removed (`Rgn.let_dead`), and so can a binary let of a pure expression (`Rgn.letpair_dead`).
"Not used" is: the rest of the region is a weakening.
-/

@[expose] public section

namespace SSA

variable {S : Sig}

open LTm Tm

namespace Rgn

variable {Γ L : Ctx S} {A B : S.Ty}

/-- (DC3), ssa.md §4.4, for a unary let: `let x = a; r ≈ r` for pure `a`, when `x` is not free in
`r`.  This is let₁-β, `⟦let x = a; r⟧ = ⟦r⟧[a/x]`. -/
theorem let_dead (a : Tm S .pure Γ A) (r : Rgn S Γ L) : Eqv (let_ a (r.ren Ren.wk)) r := by
  show LEqv (a.C (r.ren Ren.wk).tr) r.tr
  rw [tr_ren]
  exact (C_pure a _).trans (.of_eq (LTm.subst₁_wk r.tr a))

/-- (DC3), ssa.md §4.4, for a binary let: `let (x, y) = e; r ≈ r` for pure `e`, when `x` and `y`
are not free in `r`.  This is the η-rule for `⊗`. -/
theorem letpair_dead (e : Tm S .pure Γ (.prod A B)) (r : Rgn S Γ L) :
    Eqv (letpair e (r.ren (Ren.wk.comp Ren.wk))) r :=
  proof_letpair_dead e r

end Rgn

end SSA
