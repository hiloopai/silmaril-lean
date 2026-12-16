module

public import Silmaril.SSA.RARawTriples.Thms

/-! Exact representations of Neel Krishnaswami's heap resources by whole RA histories.
See NOTICES/KrishnaswamiSSA and the topic guide. -/

@[expose] public section

namespace SSA.RALockTranslation

open Nom RA SepAlg Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]

/-- Interpret the pinned invariant on finite heaps. -/
def guard (I : HInv A (Val A)) : Set (Heap A) := {h | I.pred h.val}

/-- Representation at the view key actually returned by a thread. -/
def result (Q : Set (X × Heap A)) : Set ((X × A) × WStore A (Val A)) :=
  {p | (p.1.1, p.2) ∈ post p.1.2 Q}

end SSA.RALockTranslation
