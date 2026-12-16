module

public import Silmaril.SSA.LocalDivergence.Relay.WorkerPaint.Defs
public import Silmaril.SSA.LocalDivergence.Relay.WorkerEdge.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Paint.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Relay.WorkerPaint

/-!
# Replaying worker steps with a finite capacity

A bound at both ends of a step suffices for replay. A blocked source
worker cannot take further steps, so its target tree is left unconstrained.
The replay preserves allocated names and the resulting set of known names
in Neel Krishnaswami's pool calculus. See NOTICES/KrishnaswamiSSA for
attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Nom Pool

variable {w : Worker} {n i : ℕ} {k k' : Phase}

/-- The response is unchanged whenever the source continues within the bound. -/
theorem respond_capacity {task : Task} {m : Msg} (hw : Within n (respond w task m))
    (hk : respond w task m ≠ .blocked) :
    respond (capacity w n) task m = respond w task m :=
  Proofs.WorkerPaint.respond_capacity hw hk

variable {X : Type} [Nominal ℤ X] {σ σ' τ : Config X} {p g z : PartR}
  {s : ℤ} {D B N : Finset ℤ}

/-- Replay an ordinary step at the worker's thread, leaving all other target threads unchanged. -/
theorem WEdge.replay (he : WEdge w s k σ B N k' σ')
    (hs : Step engine sem σ g s B N σ') (hf : FitsAt sem σ g z)
    (hd : Supports (↑D : Set ℤ) σ) (ht : σ.pool.val s = some (work w k, p))
    (ho : Owned w i k p) (hr : Painted w.id (.inl n) σ τ)
    (ht' : k ≠ .blocked → τ.pool.val s = some (work (capacity w n) k, paint w.id (.inl n) p))
    (hw : Within n k) (hw' : Within n k') :
    ∃ N' τ', D ∪ N' = D ∪ N ∧ Step engine sem τ g s B N' τ' ∧
      Painted w.id (.inl n) σ' τ' ∧
      (k' ≠ .blocked → ∀ p', σ'.pool.val s = some (work w k', p') →
        τ'.pool.val s = some (work (capacity w n) k', paint w.id (.inl n) p')) ∧
      (∀ t ≠ s, τ'.pool.val t = τ.pool.val t) :=
  Proofs.WorkerPaint.replay he hs hf hd ht ho hr ht' hw hw'

end SSA.LocalDivergence.Relay
