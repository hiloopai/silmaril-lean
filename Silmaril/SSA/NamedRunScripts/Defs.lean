module

public import Silmaril.SSA.PoolScripts.Defs

/-!
# Scripts with no permanent names

Neel Krishnaswami, *ssa-v2*, notes/concurrent/refinement.md §4.15,
third reading (T1) at 6c4d10a5469c7167da77163bcb62081540d55578.
Independent Silmaril construction using the existing SC script and cursor.
-/

@[expose] public section

namespace SSA.NamedRunScripts

open Nom Pool PoolScripts
open scoped ProdAlg
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

/-- The initial names are in the state. The environment admits every finite
renaming of a read, including of those names and of the learnt set. -/
abbrev observer (w : Script A W F X) (D : Finset A) : Pool.Env A W F X :=
  w.env D (fun _ => True)

/-- Local bounds for a projected word or stream. The sets K may shrink.
Names known only to the scheduler cannot fund the next part or label. -/
structure Exposure (w : Script A W F X) (D : Finset A) (K : ℕ → Finset A) : Prop where
  start : K 0 ⊆ D
  initial : Supports (↑(K 0) : Set A) (w.frame 0)
  known : ∀ i, w.active i → (w.line i).made ⊆ (w.line i).learnt
  fresh : ∀ i, w.active i → (w.line i).label.made ⊆ (w.line i).made
  next : ∀ i, w.active i → K (i+1) ⊆ K i ∪ (w.line i).made ∪ (w.line i).label.given
  part : ∀ i, w.active i → Supports (↑(K (i+1)) : Set A) (w.frame (i+1))
  label : ∀ i, w.active i →
    Supports (↑(K i ∪ (w.line i).made ∪ (w.line i).label.given) : Set A) (w.line i).label

/-- A named environment realizes the projected frames and labels from a
supported start. Marks may differ from the original outside marks. This
describes the observer alone, before testing compatibility with any pool. -/
structure Realizes (w : Script A W F X) (D : Finset A)
    (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] (q : ℕ → E.Q) : Prop where
  named : E.Named D
  start : Supports (↑D : Set A) (q 0)
  initial : E.part (q 0) = w.frame 0
  part : ∀ i, w.active i → E.part (q (i+1)) = w.frame (i+1)
  move : ∀ i, w.active i → ∃ b,
    E.move (q i) (w.line i).made (w.line i).learnt (w.line i).label b (q (i+1))

end SSA.NamedRunScripts
