module

public import Silmaril.SSA.BasePreservation.ProtectedNames.Defs

/-! # Visible names on the standard heap

Independent work on **Neel Krishnaswami**'s *ssa-v2*, base §§4.10–4.11.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace SSA.BasePreservation.Visibility

open Nom Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N]

/-- No pointer enters `D` from outside. Keys in `D` may be allocated,
and their words may contain arbitrary pointers. -/
def NoIncoming (D : Finset N) (w : Heap N) : Prop :=
  ∀ k v, k ∉ D → w.val k = some v → Disjoint (supp (𝔸 := N) v) D

/-- Start at one of the given roots and follow zero or more stored pointers. -/
def Reachable (roots : Finset N) (w : Heap N) (b : N) : Prop :=
  ∃ a ∈ roots, Relation.ReflTransGen (fun x y => w.val x = some (.name y)) a b

end SSA.BasePreservation.Visibility
