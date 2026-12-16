module

public import Silmaril.SSA.LocalDivergence.Relay.WorkerRun.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Relay.WorkerRun

/-!
# Scheduling a worker beside the silent environment

These finite runs use Neel Krishnaswami's pool calculus.
See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay
open Pool SepAlg
open scoped ProdAlg

variable {D B N : Finset ℤ} {σ σ' σ'' : Config Unit} {t v : ℤ}
variable {w : Worker} {a u : Task} {m m' : Msg} {x : ℤ} {n : ℕ}

/-- Freshness for the known names suffices for a pool step to extend the run. -/
theorem Stable.step (hs : Stable D σ) (h : Step engine sem σ emp t B N σ')
    (hd : Disjoint B D) : Path D σ (D ∪ N) σ' ∧ Stable (D ∪ N) σ' ∧ Keeps t σ σ' :=
  Proofs.WorkerRun.step hs h hd

theorem Keeps.trans (h : Keeps t σ σ') (h' : Keeps t σ' σ'') : Keeps t σ σ'' :=
  fun hv he => h' hv (h hv he)

theorem Keeps.actor (h : Keeps t σ σ') (hv : v ≠ t) (ha : ActorAt σ v w a) :
    ActorAt σ' v w a := by
  obtain ⟨p, i, ht, hp⟩ := ha
  exact ⟨p, i, h hv ht, hp⟩

/-- An announcement or key disclosure leaves the worker ready for its next task. -/
theorem send_turn (hs : Stable D σ) (hw : OnWire σ m) (ha : ActorAt σ t w a)
    (hr : respond w a m = .write m' u) :
    ∃ D' σ', Path D σ D' σ' ∧ Stable D' σ' ∧ Keeps t σ σ' ∧ OnWire σ' m' ∧ ActorAt σ' t w u :=
  Proofs.WorkerRun.send_turn hs hw ha hr

/-- A worker can create and acquire a certificate, then put its proof on the channel. -/
theorem issue_turn (hs : Stable D σ) (hw : OnWire σ m) (ha : ActorAt σ t w a)
    (hr : respond w a m = .make x n u) :
    ∃ D' σ' ℓ, Path D σ D' σ' ∧ Stable D' σ' ∧ Keeps t σ σ' ∧
      OnWire σ' (.proof ℓ w.id x n) ∧ ActorAt σ' t w u :=
  Proofs.WorkerRun.issue_turn hs hw ha hr

end SSA.LocalDivergence.Relay
