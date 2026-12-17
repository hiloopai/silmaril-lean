module

public import Silmaril.SSA.CASContinuation.Defs
public import Silmaril.SSA.CASChoice.Context.Thms

@[expose] public section
namespace SSA.CASContinuation

open Nom RAV CASChoice
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A]

/-- Scheduler code of the original source interpretation, including ghost nodes. -/
abbrev Code (A X : Type) [DecidableEq A] [Infinite A] :=
  Tree (thrSig A (Atomic.gsigW A (Atomic.Counting.IFam A))).R X

/-- A continuation may capture finitely many names. Equivariance is
required only for permutations fixing those captured names. -/
def Captures [Nominal A Y] [Nominal A X] (D : Finset A) (K : Y → Code A X) : Prop :=
  ∀ π : FinPerm A, (∀ a ∈ D, π a = a) → ∀ y, π • K y = K (π • y)

/-- Bind inside the tree before the scheduler starts. -/
noncomputable def followed [Nominal A X] (t : Code A Y) (K : Y → Code A X)
    (V : RA.View A) : CASChoice.Pool A X × Views A :=
  (St.init (Tree.bind t K), Views.init V)

end SSA.CASContinuation
