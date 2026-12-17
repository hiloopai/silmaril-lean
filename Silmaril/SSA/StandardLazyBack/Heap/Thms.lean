module

public import Silmaril.SSA.StandardLazyBack.Heap.Defs
import Silmaril.Proofs.SSA.StandardLazyBack.Heap

/-! Independent Silmaril applications of Neel Krishnaswami's standard SC
model and backward simulation at 292a0645. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.StandardLazyBack

open Nom

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Locality of this action suffices. A newly owned address must be a binder,
even if the original binders overlap the action's support. -/
theorem ownAct_of_local {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    {M : Machine A S (Heap A)} {a : S.Act} {w w' : Heap A} {B : Finset A} {b : S.Ret a.kind}
    (locality : M.LocalAct a) (step : M.ActStep a w B b w') : w'.dom ⊆ w.dom ∪ B :=
  Proofs.ownAct_of_local locality step

/-- Ownership growth in the standard thread machine, including its typed ghost steps. -/
theorem ownAct {a : (Std.modelD16 A).sig.Act} {w w' : Heap A} {B : Finset A}
    {b : (Std.modelD16 A).sig.Ret a.kind} (step : (Std.modelD16 A).Mt.ActStep a w B b w') :
    w'.dom ⊆ w.dom ∪ B :=
  Proofs.ownAct step

/-- With heap-domain ownership, a named observer and an equivariant result map
discharge all sixteen model hypotheses of the guarded backward simulation. -/
theorem backHyp {Y Z : Type} [Nominal A Y] [Nominal A Z]
    {E : Pool.Env A (Heap A) (Std.Fml A) Y} [MulAction (FinPerm A) E.Q]
    {G : Finset A} {fz : Z → Y} (named : E.Named G)
    (equiv : ∀ (π : FinPerm A) z, fz (π • z) = π • fz z) :
    V292a0645.SC.Pool.BackHyp (Std.modelD16 A).Mt Std.Fml.sem E fz Heap.dom G :=
  Proofs.backHyp named equiv

end SSA.StandardLazyBack
