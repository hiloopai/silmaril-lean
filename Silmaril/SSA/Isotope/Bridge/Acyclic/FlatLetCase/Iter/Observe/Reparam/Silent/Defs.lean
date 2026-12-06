module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent.Defs

/-! # Silent rows between visible rows: the contraction order

A row is silent when its block is operation-free (#8131's `Silent`). Its
termination certificate is a silent ranking (`SilentRank`): a silent row
jumps only to visible rows, exits, and silent rows of strictly smaller rank.
A silent cycle has no ranking, so silent cycles are never treated as
terminating.

`silentOrder g r` lists the silent rows by non-increasing rank. Inlining
them everywhere in this order removes every silent hop (`Reparam/Silent`).
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

variable {Φ : Type} {n exits : Nat}

/-- **The contraction order**: the silent rows, highest rank first. -/
def silentOrder (g : FiniteCFG Φ n exits 0) (r : Fin n → Nat) : List (Fin n) :=
  ((List.finRange n).filter fun k => Flat.opFree (g.block k)).mergeSort fun a b => decide (r b ≤ r a)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
