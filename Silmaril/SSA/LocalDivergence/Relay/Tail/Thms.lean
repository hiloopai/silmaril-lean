module

public import Silmaril.SSA.LocalDivergence.Relay.Tail.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Hidden.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Paint.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Tail

/-!
# Replaying the projected parent

An ordinary step in Neel Krishnaswami's pool calculus determines a tail
transition. Changing the worker's credential to a finite capacity preserves
that transition and the updated set of known names.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Nom Pool

variable {D K B N : Finset ℤ} {σ σ' τ : Config (Unit ⊕ Tag)} {t u y : ℤ} {g p : PartR}
  {a : Tag} {l : Tail} {l' : Option Tail} {n : ℕ}

/-- The projected continuation ignores the fresh key. -/
theorem tailCode_take (a : Tag) (x : ℤ) : parent mapped (.take a x) = tailCode a .take := rfl

/-- The public parameters and first credential id support every exposed instruction. -/
theorem tail_root (hk : params ⊆ K) (ha : a.2 ∈ K) : RootSupported K (tailCode a l) :=
  Proofs.tail_root hk ha

namespace TailEdge

theorem of_step (hg : Good engine sem D σ g) (ht : σ.pool.val t = some (tailCode a l, p))
    (hs : Step engine sem σ g t B N σ') : ∃ l', TailEdge t a l σ B N l' σ' :=
  Proofs.TailEdge.of_step hg ht hs

theorem next (h : TailEdge t a l σ B N l' σ') : TailAt σ' t a l' := by
  cases h <;> first | exact ⟨_, FMap.val_insert_self ..⟩ | exact FMap.val_erase_self ..

theorem other (h : TailEdge t a l σ B N l' σ') (hu : u ≠ t) :
    σ'.pool.val u = σ.pool.val u := by
  cases h <;> first | exact FMap.val_insert_of_ne _ hu _ | exact FMap.val_erase_of_ne _ hu

/-- Replay the same transition when the actor and environment have no share
of the replaced credential. Acquiring a lock can learn fewer names after
replacement, but the names from either deposit were already known. -/
theorem replay (h : TailEdge t a l σ B N l' σ') (hp : Painted y (.inl n) σ τ)
    (hσ : Supports (↑D : Set ℤ) σ) (hw : y ≠ wire) (hg : g.2.2.1.val y = none)
    (ht : σ.pool.val t = some (tailCode a l, p)) (hy : p.2.2.1.val y = none)
    (hu : τ.pool.val t = some (tailCode a l, paint y (.inl n) p))
    (hs : Step engine sem σ g t B N σ') :
    ∃ N' τ', Step engine sem τ g t B N' τ' ∧ D ∪ N' = D ∪ N ∧
      TailEdge t a l τ B N' l' τ' ∧ Painted y (.inl n) σ' τ' :=
  Proofs.TailEdge.replay h hp hσ hw hg ht hy hu hs

end TailEdge
end SSA.LocalDivergence.Relay
