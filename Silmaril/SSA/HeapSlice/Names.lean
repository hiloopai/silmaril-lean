module

public import Silmaril.SSA.HeapSlice.Defs
import Silmaril.Proofs.SSA.HeapSlice.Names

/-!
# Normalized representatives of name restriction

New proofs matching Neel Krishnaswami's *ssa-v2*, `notes/heap-monad.md`
§3 to the more general representatives of `SSA.Nom.Res`. The action,
support formula and equivariant map already exist in the pinned development.
-/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA.Nom

variable {A X Y : Type*} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]

/-- Public support is invariant. Only names in the two private sets need move. -/
theorem confined {x y : X} {s t : Finset A} (hs : s ⊆ supp x) (ht : t ⊆ supp y)
    (e : Res.mk s x = Res.mk t y) :
    supp x \ s = supp y \ t ∧ ∃ π : FinPerm A, π • x = y ∧ s.map π.toEmbedding = t ∧
      (∀ a ∈ supp x \ s, π a = a) ∧ (∀ a ∉ s ∪ t, π a = a) :=
  Proofs.confined hs ht e

/-- On normalized representatives equality is exactly the relation in §3.1. -/
theorem normalized_eq_iff {x y : X} {s t : Finset A} (hs : s ⊆ supp x) (ht : t ⊆ supp y) :
    Res.mk s x = Res.mk t y ↔ ∃ π : FinPerm A, π • x = y ∧ s.map π.toEmbedding = t ∧
      (∀ a ∈ supp x \ s, π a = a) :=
  Proofs.normalized_eq_iff hs ht

/-- A normalized representative with private names outside a finite set. -/
theorem fresh (o : Res A X) (b : Finset A) :
    ∃ s x, o = Res.mk s x ∧ s ⊆ supp x ∧ Disjoint s b :=
  Proofs.fresh o b

/-- Two classes admit representatives simultaneously fresh for one another. -/
theorem apart (o : Res A X) (p : Res A Y) (b : Finset A) :
    ∃ s x t y, o = Res.mk s x ∧ p = Res.mk t y ∧ s ⊆ supp x ∧ t ⊆ supp y ∧
      Disjoint s (b ∪ supp y) ∧ Disjoint t (b ∪ supp x) :=
  Proofs.apart o p b

end Silmaril.SSA.HeapSlice
