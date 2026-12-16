module

public import Silmaril.SSA.LocalDivergence.Relay.ParentRun.Defs
public import Silmaril.SSA.LocalDivergence.Relay.WorkerRun.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Relay.ParentRun

/-!
# Parent turns on the linked source schedule

Each turn is a nonempty sequence of steps in Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay

variable {D : Finset ℤ} {σ σ' : Config Unit} {a : Tag} {x : ℤ} {m : Msg}

/-- A worker turn leaves the parent and its share in place. -/
theorem Keeps.parent {t : ℤ} {n : ℕ} {c : Code Unit}
    (h : Keeps t σ σ') (ht : seed ≠ t) (hp : ParentAt σ n c) : ParentAt σ' n c := by
  obtain ⟨p, he, hs⟩ := hp
  exact ⟨p, h ht he, hs⟩

/-- Pick a fresh key, mint a credential linked to `x`, and transfer the
credential and half the parent's channel share to a fresh worker. -/
theorem fork_turn (hs : Stable D σ) (hm : OnWire σ m) (hp : ParentAt σ a.1 (loopS a x)) :
    ∃ D' σ' t w, Path D σ D' σ' ∧ Stable D' σ' ∧ Keeps seed σ σ' ∧ OnWire σ' m ∧
      ParentAt σ' (a.1 + 1) (parent loopS (.take (updated a w.id) w.key)) ∧
      ActorAt σ' t w (.start (decide (a.1 = 0))) ∧ w.credit = .inr x ∧ t ∉ σ.pool.dom :=
  Proofs.fork_turn hs hm hp

/-- Read the matching certificate under the channel lock, return it with its
attachment, and resume the source loop with the next level and key. -/
theorem finish_turn (hs : Stable D σ) (hm : OnWire σ m)
    (hp : ParentAt σ (a.1 + 1) (parent loopS (.take a x))) (ha : accepts a m = true) :
    ∃ D' σ', Path D σ D' σ' ∧ Stable D' σ' ∧ Keeps seed σ σ' ∧ OnWire σ' m ∧
      ParentAt σ' (a.1 + 1) (loopS (advance a) x) :=
  Proofs.finish_turn hs hm hp ha

end SSA.LocalDivergence.Relay
