module

public import Silmaril.SSA.LexEquations.Reflection.Defs
import Silmaril.Proofs.SSA.LexEquations.Reflection

/-! # What the converse of (E3) requires -/

public section

namespace SSA.LexEquations

variable {S : Sig} {Γ L : Ctx S} {M : S.LTy}

/-- λ_lab regions read back with no expression iteration. -/
theorem backRgn_paper (q : Reg S Γ M) : IsPaper q.backRgn :=
  Proofs.backRgn_paper q

/-- The same restriction holds at every leaf of a label term. -/
theorem fam_paper {N : S.LTy} (t : Lbl S Γ M N) {A : S.Ty} (x : Var (leaves N) A) :
    IsPaper (t.fam x) :=
  Proofs.fam_paper t x

/-- Readback into the original list of exits produces paper syntax. -/
theorem readback_paper (q : Reg S Γ (lty L)) : IsPaper (readback q) :=
  Proofs.readback_paper q

/-- (B2) with the original exits, without an explicit flattening substitution. -/
theorem tr_readback (q : Reg S Γ (lty L)) : LEqv (readback q).tr q :=
  Proofs.tr_readback q

/-- Exact criterion for the unextended converse at a given interface. -/
theorem reflection_iff (Γ L : Ctx S) :
    (∀ r s : Rgn S Γ L, IsPaper r → IsPaper s → Rgn.Eqv r s → RegionEq r s) ↔
      (∀ q q' : Reg S Γ (lty L), LEqv q q' → RegionEq (readback q) (readback q')) ∧
      (∀ r : Rgn S Γ L, IsPaper r → RegionEq (readback r.tr) r) :=
  Proofs.reflection_iff Γ L

/-- Full reflection of inherited equality into expression rules plus iteration.
The codes are λ_iter terms, even when the input regions are in paper syntax. -/
theorem inherited_iff_code {r s : Rgn S Γ L} :
    Rgn.Eqv r s ↔ ExprEq .iter r.tr.D s.tr.D :=
  LEqv.iff_D_reg.trans ExprEq.iter_iff.symm

/-- Every λ_lab equation over list exits reflects into inherited equality. -/
theorem readback_iff {q q' : Reg S Γ (lty L)} :
    Rgn.Eqv (readback q) (readback q') ↔ LEqv q q' :=
  ⟨fun h => (tr_readback q).symm.trans (LEqv.trans h (tr_readback q')),
   fun h => (tr_readback q).trans (h.trans (tr_readback q').symm)⟩

/-- Even regions with iteration in their expressions have paper representatives. -/
theorem exists_paper (r : Rgn S Γ L) : ∃ s, IsPaper s ∧ Rgn.Eqv s r :=
  ⟨readback r.tr, readback_paper _, Rgn.back_tr r⟩

end SSA.LexEquations
