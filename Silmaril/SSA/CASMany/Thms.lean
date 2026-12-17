module

public import Silmaril.SSA.CASMany.Fork.Thms
import Silmaril.Proofs.SSA.CASMany.Total
import Silmaril.Proofs.SSA.CASMany.Init

/-! Totality for any finite initialized roster of Neel Krishnaswami's
original increment threads. See also the exact exits and worst-case
schedules in `CASMany.Run.Thms`. -/

public section
namespace SSA.CASMany

open RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] {s : Finset (Thr A)} {l : A} {σ : Pool A} {t : ℕ}

/-- The initial roster condition is exactly one original increment per thread. -/
theorem roster_iff :
    Roster l s (initial s) σ ↔ σ.threads = s ∧
      ∀ i ∈ s, σ.tree i = some (Tree.forget (Atomic.incr (Atomic.CASUse.IFml A) l)) :=
  Proofs.roster_iff

/-- Start at a single zero message. No condition on other locations or their views. -/
theorem init_ra (frame : Mem A) {V : Views A} {P : RA.View A} (hs : Roster l s (initial s) σ)
    (ht : 0 < t) (pub : P.ts l = t) (seen : ∀ i ∈ s, (V.view i).ts l = t) :
    RState l s t frame (initial s) (σ, V) (frame.insert l ⟨Hist.one t ht (.num 0, P)⟩) :=
  Proofs.init_ra frame hs ht pub seen

/-- Last-value projection and preservation of the frame. -/
theorem frame_values {H : Hist A} {k : ℕ} (log : Numbered l t k H) (frame : Mem A) :
    erase (frame.insert l ⟨H⟩) = (erase frame).set l (.num k) ∧
      ∀ a ≠ l, (frame.insert l ⟨H⟩).val a = frame.val a :=
  Proofs.frame_values log frame

variable [Infinite A] {b : Tally (Thr A)} {d : Pool A × Views A} {frame m : Mem A}

/-- All legal RA schedules terminate. For the initialized state, use `start` for `v`. -/
theorem ra_total (hs : RState l s t frame b d m) (v : Valid s b) :
    ¬ RPoolFaults (Atomic.mach A) d m ∧ ¬ RPoolDeadlocks9BA (Atomic.mach A) d m ∧
      ¬ RPoolDiverges (Atomic.mach A) d m :=
  Proofs.ra_total hs v

/-- The same progress result under strong SC. -/
theorem sc_total (h : Heap A) (hs : Roster l s b σ) (v : Valid s b) :
    ¬ (strong A).PoolFaults σ (h.set l (.num b.writes)) ∧
      ¬ (strong A).PoolDeadlocks σ (h.set l (.num b.writes)) ∧
      ¬ (strong A).PoolDiverges σ (h.set l (.num b.writes)) :=
  Proofs.sc_total h hs v

end SSA.CASMany
