module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffR.Thms

/-!
# A nonreturning base program for the standard SC heap

Silmaril, 17 December 2026. This construction uses Neel Krishnaswami's
typed thread machine and the run effect of *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.10 (L17–L20)
at `85c8a51549491e30ec0193ed6b5333229ba071b8`.
-/

@[expose] public section

namespace SSA.RunEffects.DetLoop

open Designated.SC.Std

variable {A X : Type} [DecidableEq A] [Infinite A]

/-- Free each listed address, then diverge. No ghost or thread action occurs. -/
noncomputable def freeThenBot : List A → Tree (model A).sig.R X
  | [] => ⊥
  | a :: as => Tree.node (freeA a) (fun _ => freeThenBot as)

/-- Only the addresses owned at entry are freed. The order can be arbitrary. -/
noncomputable def clearHeap (w : Heap A) : Tree (model A).sig.R X :=
  freeThenBot w.dom.toList

end SSA.RunEffects.DetLoop
