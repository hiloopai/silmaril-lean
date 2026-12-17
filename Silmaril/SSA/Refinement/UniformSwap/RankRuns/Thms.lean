module

public import Silmaril.SSA.Refinement.UniformSwap.RankRuns.Defs
import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankRuns

/-!
# The revised pool order with all ordinal tests validates feedback

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC

open _root_.SSA.Designated.Ref
open Nom Pool Pool.UniformSwap SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (T : ThrModel I.toInterpretation N)
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a)

/-- With finite branching of internal steps modulo renaming, all
five observations and both mark tests transfer through feedback.
Neither the observer nor the set of names has to be finite. -/
theorem EqSem.ranked_unif (branch : ∀ (X : Type) [Nominal A X], LocalDivergence.FiniteBranching I.Mt T.sem X) :
    (EqSem.ranked T he hi hw hl).Unif :=
  MarkProofs.ranked_unif T he hi hw hl branch

end SSA.Designated.SC
