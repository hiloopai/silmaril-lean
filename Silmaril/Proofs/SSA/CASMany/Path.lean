module

public import Silmaril.SSA.CASMany.Run.Defs

/-! Both directions of the counted correspondence, retaining the
actual end roster. No fairness or latest-message premise. -/

public section
namespace SSA.CASMany.Proofs

open RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] [Infinite A] {l : A} {t k : ℕ} {s : Finset (Thr A)}
    {b c : Tally (Thr A)} {B : Finset A} {d e : Pool A × Views A} {m n frame : Mem A}
    {σ τ : Pool A} {h g : Heap A} {x : Val A} {U : RA.View A}

theorem ra_count :
    RPoolExitsN9BA (Atomic.mach A) k d m B x U n ↔
      ∃ e, RAPath A k d m B e n ∧ e.1.Done x ∧ e.2.view Thr.main = U := by
  constructor
  · intro r
    induction r with
    | done h => exact ⟨_, .nil .., h, rfl⟩
    | step h _ ih =>
      obtain ⟨_, p, stop⟩ := ih
      exact ⟨_, .cons h p, stop⟩
  · rintro ⟨_, p, stop, rfl⟩
    induction p with
    | nil => exact .done stop
    | cons h _ ih => exact .step h (ih stop)

theorem sc_count :
    (strong A).PoolExitsN k σ h B x g ↔ ∃ τ, SCPath A k σ h B τ g ∧ τ.Done x := by
  constructor
  · intro r
    induction r with
    | done h => exact ⟨_, .nil .., h⟩
    | step h _ ih =>
      obtain ⟨_, p, stop⟩ := ih
      exact ⟨_, .cons h p, stop⟩
  · rintro ⟨_, p, stop⟩
    induction p with
    | nil => exact .done stop
    | cons h _ ih => exact .step h (ih stop)

theorem ra_path (hs : RState l s t frame b d m) (v : Valid s b) (r : RAPath A k d m B e n) :
    B = ∅ ∧ ∃ c, Run false b k c ∧ RState l s t frame c e n := by
  induction r generalizing b with
  | nil => exact ⟨rfl, _, .nil _, hs⟩
  | cons move _ ih =>
    obtain ⟨rfl, _, _, _, tr, _, _, next⟩ := (ra_step hs v).1 move
    obtain ⟨rfl, _, tail, post⟩ := ih next (conserve v tr)
    exact ⟨Finset.union_empty _, _, .step tr tail, post⟩

theorem sc_path (hs : Roster l s b σ) (v : Valid s b) (r : SCPath A k σ (h.set l (.num b.writes)) B τ g) :
    B = ∅ ∧ ∃ c, Run true b k c ∧ Roster l s c τ ∧ g = h.set l (.num c.writes) := by
  generalize eq : h.set l (.num b.writes) = o at r
  induction r generalizing b with
  | nil => exact ⟨rfl, _, .nil _, hs, eq.symm⟩
  | cons move _ ih =>
    rw [← eq] at move
    obtain ⟨rfl, _, _, tr, rfl, rfl⟩ := (sc_step h hs v).1 move
    obtain ⟨rfl, _, tail, post⟩ := ih (hs.update v tr) (conserve v tr) rfl
    exact ⟨Finset.union_empty _, _, .step tr tail, post⟩

theorem ra_schedule (hs : RState l s t frame b d m) (v : Valid s b) (r : Run false b k c) :
    ∃ e n, RAPath A k d m ∅ e n ∧ RState l s t frame c e n := by
  induction r generalizing d m with
  | nil => exact ⟨_, _, .nil .., hs⟩
  | step tr _ ih =>
    obtain ⟨_, _, _, move, next⟩ := ra_realize hs v tr
    obtain ⟨e, n, path, post⟩ := ih next (conserve v tr)
    exact ⟨e, n, by simpa only [Finset.union_empty] using Steps.cons move path, post⟩

theorem sc_schedule (h : Heap A) (hs : Roster l s b σ) (v : Valid s b) (r : Run true b k c) :
    ∃ τ, SCPath A k σ (h.set l (.num b.writes)) ∅ τ (h.set l (.num c.writes)) ∧ Roster l s c τ := by
  induction r generalizing σ with
  | nil => exact ⟨_, .nil .., hs⟩
  | step tr _ ih =>
    have move := (sc_step h hs v).2 ⟨rfl, _, _, tr, rfl, rfl⟩
    obtain ⟨τ, path, post⟩ := ih (hs.update v tr) (conserve v tr)
    exact ⟨τ, by simpa only [Finset.union_empty] using Steps.cons move path, post⟩

end SSA.CASMany.Proofs
