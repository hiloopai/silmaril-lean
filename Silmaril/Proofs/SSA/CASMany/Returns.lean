module

public import Silmaril.Proofs.SSA.CASMany.Complete

public section
namespace SSA.CASMany.Proofs

open RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] [Infinite A] {l : A} {t k j : ℕ} {s : Finset (Thr A)}
    {B : Finset A} {d : Pool A × Views A} {m n frame : Mem A} {σ : Pool A} {x : Val A} {U : RA.View A}

theorem ra_attain (hs : RState l s t frame (initial s) d m) (hj : j < s.card) :
    ∃ U n, RPoolExitsN9BA (Atomic.mach A) (triangular s.card) d m ∅ (.num j) U n := by
  have main := hs.roster.threads ▸ d.1.main_mem_threads
  obtain ⟨rank, eq, cover⟩ := place main hj
  obtain ⟨e, n, path, post⟩ := ra_sharp hs cover
  exact ⟨_, n, ra_count.2 ⟨e, path, eq ▸ done post, rfl⟩⟩

theorem sc_attain (h : Heap A) (hs : Roster l s (initial s) σ) (hj : j < s.card) :
    (strong A).PoolExitsN (triangular s.card) σ (h.set l (.num 0)) ∅ (.num j) (h.set l (.num s.card)) := by
  have main := hs.threads ▸ σ.main_mem_threads
  obtain ⟨rank, eq, cover⟩ := place main hj
  obtain ⟨τ, path, post⟩ := sc_sharp h hs cover
  exact sc_count.2 ⟨τ, path, eq ▸ done post⟩

private theorem uncount (r : RPoolExitsN9BA (Atomic.mach A) k d m B x U n) :
    RPoolExits (Atomic.mach A) d m B x n := by
  induction r with
  | done h => exact .done h
  | step h _ ih => exact .step h ih

theorem ra_returns_iff (hs : RState l s t frame (initial s) d m) :
    (∃ B n, RPoolExits (Atomic.mach A) d m B x n) ↔ ∃ j < s.card, x = .num j := by
  constructor
  · rintro ⟨_, _, run⟩
    obtain ⟨_, v⟩ := run.exitsV
    obtain ⟨_, r⟩ := v.exitsN
    obtain ⟨e, p, stop, _⟩ := ra_count.1 r
    obtain ⟨_, _, _, _, _, post, eq, _⟩ := ra_complete hs p stop
    exact ⟨_, post.lt _ (post.threads ▸ e.1.main_mem_threads), eq⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨_, n, r⟩ := ra_attain hs hj
    exact ⟨∅, n, uncount r⟩

theorem sc_returns_iff (h : Heap A) (hs : Roster l s (initial s) σ) :
    (∃ B g, (strong A).PoolExits σ (h.set l (.num 0)) B x g) ↔ ∃ j < s.card, x = .num j := by
  constructor
  · rintro ⟨_, _, run⟩
    obtain ⟨_, r⟩ := run.exitsN
    obtain ⟨τ, p, stop⟩ := sc_count.1 r
    obtain ⟨_, _, _, _, _, post, eq⟩ := sc_complete hs p stop
    exact ⟨_, post.lt _ (post.threads ▸ τ.main_mem_threads), eq⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨_, _, (sc_attain h hs hj).exits⟩

end SSA.CASMany.Proofs
