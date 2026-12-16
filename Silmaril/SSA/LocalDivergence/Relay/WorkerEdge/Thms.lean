module

public import Silmaril.SSA.LocalDivergence.Relay.WorkerEdge.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Owned.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Turns.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.WorkerEdge

/-!
# Extracting worker transitions

Each ordinary step from a worker with its prescribed resources determines
a transition with those resources at the next phase. Other workers keep
their trees and parts. See NOTICES/KrishnaswamiSSA for the attribution
and source revision of Neel Krishnaswami's pool calculus.
-/

public section
namespace SSA.LocalDivergence.Relay.WEdge

open Pool
variable {X : Type} {w : Worker} {s t : ℤ} {i : ℕ} {k k' : Phase}
  {σ σ' : Config X} {g p z : PartR} {B N : Finset ℤ}

theorem of_step (hF : FitsAt sem σ g z) (ht : σ.pool.val s = some (work w k, p))
    (ho : Owned w i k p) (hs : Step engine sem σ g s B N σ') :
    ∃ k', WEdge w s k σ B N k' σ' ∧
      ∃ p', σ'.pool.val s = some (work w k', p') ∧ Owned w i k' p' :=
  Proofs.WorkerEdge.of_step hF ht ho hs

theorem other (h : WEdge w s k σ B N k' σ') (hne : t ≠ s) :
    σ'.pool.val t = σ.pool.val t := by
  cases h <;> exact FMap.val_insert_of_ne _ hne _

theorem pool_dom (h : WEdge w s k σ B N k' σ') : σ'.pool.dom = σ.pool.dom :=
  Proofs.WorkerEdge.pool_dom h

end SSA.LocalDivergence.Relay.WEdge
