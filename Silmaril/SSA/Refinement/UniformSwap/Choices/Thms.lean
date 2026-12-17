module

public import Silmaril.SSA.LocalDivergence.Outcomes.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.MetaAx.Thms
import Silmaril.Proofs.SSA.Refinement.UniformSwap.Choices

/-!
# Finite branching for the designated standard machine

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std

open _root_.SSA.Ref _root_.SSA.Std
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Every successful instruction of the designated SC thread machine
has finitely many nominal outcomes. Binary choice is included. -/
theorem thread_choices (a : (model A).sig.Act) (w : Heap A) {O}
    (hs : (model A).Mt.step a w = some O) : O.Finite :=
  Proofs.thread_choices a w hs

/-- Good supported standard pools branch finitely modulo fresh renaming.
This places no restriction on environment moves. -/
theorem finiteBranching (X : Type) [Nominal A X] :
    LocalDivergence.FiniteBranching (model A).Mt (thr A).sem X :=
  LocalDivergence.finiteBranching Heap.w1 (Designated.Ref.Model.mt_persAct localActD16 Heap.w1)
    (Designated.Ref.Model.mt_equivariant equivariantD16) (thr A).sem_smul (fun a w _ h => thread_choices a w h)

end SSA.Designated.SC.Std
