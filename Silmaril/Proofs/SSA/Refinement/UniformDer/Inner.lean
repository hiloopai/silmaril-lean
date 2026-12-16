module

public import Silmaril.SSA.Refinement.UniformDer.Premise.Defs

/-!
# A pool equation separated by equality at a type

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.UniformDer

open Nom Pool
open _root_.SSA.Ref _root_.SSA.Designated.SC _root_.SSA.Designated.Ref
open scoped Pointwise ProdAlg

namespace Proofs

open Uniform Uniform.Labels
open scoped PoolTraces.Uniformity

theorem not_inner : ¬ premise.Holds inner := by
  intro eq
  have h : Designated.SC.CEqLab inner K feedbackL feedbackR M :=
    Designated.SC.CEqLab.fixUnif equivariant w1
      (Designated.SC.EqSem.ofTEq_unif equivariant noInvent w1)
      pureErase validExit validSource validTarget validErase eq
  exact feedbackNe (Designated.Ref.CEqJ.holds_pool_of_teq equivariant noInvent w1 localAct
    (j := .lab K feedbackL feedbackR M) h)

end Proofs

end SSA.Refinement.UniformDer
