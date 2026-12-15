module

public import Silmaril.SSA.Krishnaswami.Lex.Eqv.Thms
public import Silmaril.SSA.Krishnaswami.Complete.Complete.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lex/Sem.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The inherited equality is semantic equality (ssa.md §2.4)

A region denotes what its translation denotes.  `Rgn.Eqv.iff_interp`: `r ≈ r'` exactly when `r`
and `r'` have the same denotation in every model, by soundness and completeness of λ_lab.
-/

@[expose] public section

namespace SSA

open CategoryTheory

variable {S : Sig}

/-- ssa.md §2.4: the inherited theory is the largest one that is sound for the class of
models. -/
theorem Rgn.Eqv.iff_interp {Γ L : Ctx S} {r r' : Rgn S Γ L} :
    Rgn.Eqv r r' ↔ ∀ (V : Type) [Category.{0} V] [CartesianMonoidalCategory V] [Distributive V]
      (K : IndexedElgotFreyd.{0} V) (I : Interp S K), I.interpL r.tr = I.interpL r'.tr :=
  LEqv.iff_interp

end SSA
