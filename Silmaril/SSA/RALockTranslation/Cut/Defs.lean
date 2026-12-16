module

public import Silmaril.SSA.RALockTranslation.Source.Thms

/-! Intermediate heap assertions in Neel Krishnaswami's §8.7
thread machine. See NOTICES/KrishnaswamiSSA for provenance. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Machine Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
  {P : Set (Heap A)} {Q : Set (Y × Heap A)}
  {b : Tree (sourceSig A).R X} {k : X → Tree (sourceSig A).R Y}
  {s t u : Finset A}

/-- Framed weakest liberal preconditions at the entries of k. -/
def needed (k : X → Tree (sourceSig A).R Y) (Q : Set (Y × Heap A)) : Set (X × Heap A) :=
  {z | (heapThreads A).Triple (k z.1) {z.2} Q}

end SSA.RALockTranslation
