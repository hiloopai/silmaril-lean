module

public import Silmaril.SSA.CASMany.Run.Defs
import Silmaril.Proofs.SSA.CASMany.Returns
import Silmaril.Proofs.SSA.CASMany.JoinPath

/-! Arbitrary finite contention on an initialized roster of Neel
Krishnaswami's increment threads. Each successful CAS linearizes
one call. Mismatches count as steps but never as writes. -/

public section
namespace SSA.CASMany

theorem Steps.append {A C M : Type} [DecidableEq A] {step : C → M → Finset A → C → M → Prop}
    {i j : ℕ} {d e f : C} {m n o : M} {B D : Finset A}
    (u : Steps step i d m B e n) (v : Steps step j e n D f o) :
    Steps step (i + j) d m (B ∪ D) f o :=
  Proofs.append_path u v

open RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] {l : A} {t k j : ℕ} {s : Finset (Thr A)}
    {b c : Tally (Thr A)} {B : Finset A} {d e : Pool A × Views A} {m n frame : Mem A}
    {σ τ : Pool A} {h g : Heap A} {x : Val A} {U : RA.View A}

/-- Only the main result is returned by the scheduler. -/
theorem Results.done {rank : Thr A → ℕ} (h : Results s σ rank) : σ.Done (.num (rank Thr.main)) :=
  Proofs.done h

variable [Infinite A] {rank : Thr A → ℕ}

/-- Concrete end roster of a counted RA exit. -/
theorem ra_count :
    RPoolExitsN9BA (Atomic.mach A) k d m B x U n ↔
      ∃ e, RAPath A k d m B e n ∧ e.1.Done x ∧ e.2.view Thr.main = U :=
  Proofs.ra_count

theorem sc_count :
    (strong A).PoolExitsN k σ h B x g ↔ ∃ τ, SCPath A k σ h B τ g ∧ τ.Done x :=
  Proofs.sc_count

/-- Every prefix induces a schedule of the same length. -/
theorem ra_path (hs : RState l s t frame b d m) (v : Valid s b) (r : RAPath A k d m B e n) :
    B = ∅ ∧ ∃ c, Run false b k c ∧ RState l s t frame c e n :=
  Proofs.ra_path hs v r

theorem sc_path (hs : Roster l s b σ) (v : Valid s b) (r : SCPath A k σ (h.set l (.num b.writes)) B τ g) :
    B = ∅ ∧ ∃ c, Run true b k c ∧ Roster l s c τ ∧ g = h.set l (.num c.writes) :=
  Proofs.sc_path hs v r

/-- Every allowed schedule can run in the RA pool. -/
theorem ra_schedule (hs : RState l s t frame b d m) (v : Valid s b) (r : Run false b k c) :
    ∃ e n, RAPath A k d m ∅ e n ∧ RState l s t frame c e n :=
  Proofs.ra_schedule hs v r

theorem sc_schedule (h : Heap A) (hs : Roster l s b σ) (v : Valid s b) (r : Run true b k c) :
    ∃ τ, SCPath A k σ (h.set l (.num b.writes)) ∅ τ (h.set l (.num c.writes)) ∧ Roster l s c τ :=
  Proofs.sc_schedule h hs v r

/-- Exact permutation, memory, timestamp of every worker and aggregate retry bound. -/
theorem ra_complete (hs : RState l s t frame (initial s) d m) (p : RAPath A k d m B e n) (stop : e.1.Done x) :
    B = ∅ ∧ s.card ≤ k ∧ k - s.card ≤ s.card * (s.card - 1) / 2 ∧
      (∃ H, n = frame.insert l ⟨H⟩ ∧ Numbered l t s.card H) ∧
      ∃ rank, Results s e.1 rank ∧ x = .num (rank Thr.main) ∧
        ∀ i ∈ s, (e.2.view i).ts l = t + (rank i + 1) :=
  Proofs.ra_complete hs p stop

theorem sc_complete (hs : Roster l s (initial s) σ) (p : SCPath A k σ (h.set l (.num 0)) B τ g)
    (stop : τ.Done x) :
    B = ∅ ∧ s.card ≤ k ∧ k - s.card ≤ s.card * (s.card - 1) / 2 ∧ g = h.set l (.num s.card) ∧
      ∃ rank, Results s τ rank ∧ x = .num (rank Thr.main) :=
  Proofs.sc_complete hs p stop

/-- Every permutation occurs even at the maximum length. A surjection from
the roster onto its old values suffices. -/
theorem ra_sharp (hs : RState l s t frame (initial s) d m) (cover : ∀ j < s.card, ∃ i ∈ s, rank i = j) :
    ∃ e n, RAPath A (triangular s.card) d m ∅ e n ∧ Results s e.1 rank :=
  Proofs.ra_sharp hs cover

/-- Strong SC attains the same bound with any winner order. -/
theorem sc_sharp (h : Heap A) (hs : Roster l s (initial s) σ) (cover : ∀ j < s.card, ∃ i ∈ s, rank i = j) :
    ∃ τ, SCPath A (triangular s.card) σ (h.set l (.num 0)) ∅ τ (h.set l (.num s.card)) ∧ Results s τ rank :=
  Proofs.sc_sharp h hs cover

/-- An actual longest exit with the prescribed main result. -/
theorem ra_attain (hs : RState l s t frame (initial s) d m) (hj : j < s.card) :
    ∃ U n, RPoolExitsN9BA (Atomic.mach A) (triangular s.card) d m ∅ (.num j) U n :=
  Proofs.ra_attain hs hj

theorem sc_attain (h : Heap A) (hs : Roster l s (initial s) σ) (hj : j < s.card) :
    (strong A).PoolExitsN (triangular s.card) σ (h.set l (.num 0)) ∅ (.num j) (h.set l (.num s.card)) :=
  Proofs.sc_attain h hs hj

/-- Exact observable return set in the ordinary RA scheduler. -/
theorem ra_returns_iff (hs : RState l s t frame (initial s) d m) :
    (∃ B n, RPoolExits (Atomic.mach A) d m B x n) ↔ ∃ j < s.card, x = .num j :=
  Proofs.ra_returns_iff hs

theorem sc_returns_iff (h : Heap A) (hs : Roster l s (initial s) σ) :
    (∃ B g, (strong A).PoolExits σ (h.set l (.num 0)) B x g) ↔ ∃ j < s.card, x = .num j :=
  Proofs.sc_returns_iff h hs

end SSA.CASMany
