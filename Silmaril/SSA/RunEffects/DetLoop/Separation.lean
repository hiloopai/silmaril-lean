module

public import Silmaril.SSA.RunEffects.DetLoop.Heap
import Silmaril.Proofs.SSA.RunEffects.DetLoop.Separation

/-!
The observer of Silmaril's DivergentChoice example claims the entire
original heap. It separates the release program from plain bottom in
Neel Krishnaswami's order, even with extra reserved names.
-/

public section

namespace SSA.RunEffects.DetLoop

open Nom SepAlg Pool Designated.SC.Std
open scoped ProdAlg

variable {A F Y : Type} [DecidableEq A] [Infinite A] [Nominal A F] [Nominal A Y]
  {sem : F → Set (Part A (Heap A) F)} {D : Finset A} {ls : List A} {w : Heap A}

/-- A named observer can claim the released nonempty heap. Plain bottom
keeps those cells, so even the four-clause comparison fails at every
reservation. This example starts with no thread tokens. -/
theorem freeThenBot_not_below_bot (nd : ls.Nodup) (all : ls.toFinset = w.dom) (live : w.dom.Nonempty) :
    ¬ ShowsLeS (model A).Mt sem (fun _ => ∅) D (freeThenBot Y ls).thrF ⊥ (w, emp) :=
  Proofs.freeThenBot_not_below_bot nd all live

end SSA.RunEffects.DetLoop
