module

public import Silmaril.Proofs.SSA.CASCounterPair.Progress

/-! Invert and construct counted executions starting at any phase. -/

public section
namespace SSA.CASCounterPair.Proofs

open Nom RAV Silmaril.SSA.MixedSCBounds
variable {p q : Phase} {f : Side}

private theorem earlier (edge : Next p q) (h : q.allows f) : p.allows f := by
  cases edge <;> first | exact h | exact True.intro

private theorem later (h : p.allows f) (pos : 0 < p.remaining) :
    ∃ q, Next p q ∧ q.allows f := by
  cases p with
  | race => exact ⟨_, .win f, rfl⟩
  | won _ => exact ⟨_, .miss _, h⟩
  | retry _ => exact ⟨_, .hit _, h⟩
  | both _ => exact ⟨_, .join _, h⟩
  | joined _ => exact (Nat.lt_irrefl 0 pos).elim

private theorem terminal (h : p.allows f) (e : 0 = p.remaining) : p = .joined f := by
  cases p <;> cases e
  exact congrArg Phase.joined h.symm

variable {A : Type} [DecidableEq A] [Infinite A] (l a : A) (m : Mem A) (V : RA.View A)
    (t : ℕ) (ht : 0 < t) {d : ℕ} {B : Finset A} {x : Val A} {U : RA.View A} {n : Mem A}

theorem ra_tail :
    RPoolExitsN9BA (Atomic.mach A) d (p.pool l a, p.views V l a t) (p.mem m V l t ht) B x U n ↔
      d = p.remaining ∧ B = ∅ ∧ (∃ f, p.allows f ∧ x = .num f.result) ∧
        U = V.set l (t + 2) ∧ n = m.insert l ⟨CASCounterTermination.history V l t ht 2⟩ := by
  induction d generalizing p B with
  | zero =>
    constructor
    · intro r
      cases r with
      | done endTree =>
        obtain ⟨f, rfl, rfl⟩ := done_only l a endTree
        exact ⟨rfl, rfl, ⟨f, rfl, rfl⟩, rfl, rfl⟩
    · rintro ⟨e, rfl, ⟨f, h, rfl⟩, rfl, rfl⟩
      rw [terminal h e]
      exact .done (done l a f)
  | succ d ih =>
    constructor
    · intro r
      cases r with
      | step s tail =>
        obtain ⟨rfl, q, edge, rfl, rfl⟩ := (ra_step l a m V t ht).1 s
        obtain ⟨e, rfl, ⟨f, h, hx⟩, post⟩ := ih.1 tail
        exact ⟨by rw [e, tick edge], Finset.union_empty _, ⟨f, earlier edge h, hx⟩, post⟩
    · rintro ⟨e, rfl, ⟨f, h, hx⟩, post⟩
      obtain ⟨q, edge, hq⟩ := later h (e ▸ Nat.succ_pos d)
      have next := (ra_step l a m V t ht).2 ⟨rfl, q, edge, rfl, rfl⟩
      have tail := ih.2 ⟨Nat.succ.inj (e.trans (tick edge)), rfl, ⟨f, hq, hx⟩, post⟩
      simpa only [Finset.union_empty] using RPoolExitsN9BA.step next tail

theorem sc_tail (w : Heap A) {g : Heap A} :
    (strong A).PoolExitsN d (p.pool l a) (p.heap w l) B x g ↔
      d = p.remaining ∧ B = ∅ ∧ (∃ f, p.allows f ∧ x = .num f.result) ∧ g = w.set l (.num 2) := by
  induction d generalizing p B with
  | zero =>
    constructor
    · intro r
      cases r with
      | done endTree =>
        obtain ⟨f, rfl, rfl⟩ := done_only l a endTree
        exact ⟨rfl, rfl, ⟨f, rfl, rfl⟩, rfl⟩
    · rintro ⟨e, rfl, ⟨f, h, rfl⟩, rfl⟩
      rw [terminal h e]
      exact .done (done l a f)
  | succ d ih =>
    constructor
    · intro r
      cases r with
      | step s tail =>
        obtain ⟨rfl, q, edge, rfl, rfl⟩ := (sc_step l a w).1 s
        obtain ⟨e, rfl, ⟨f, h, hx⟩, post⟩ := ih.1 tail
        exact ⟨by rw [e, tick edge], Finset.union_empty _, ⟨f, earlier edge h, hx⟩, post⟩
    · rintro ⟨e, rfl, ⟨f, h, hx⟩, post⟩
      obtain ⟨q, edge, hq⟩ := later h (e ▸ Nat.succ_pos d)
      have next := (sc_step l a w).2 ⟨rfl, q, edge, rfl, rfl⟩
      have tail := ih.2 ⟨Nat.succ.inj (e.trans (tick edge)), rfl, ⟨f, hq, hx⟩, post⟩
      simpa only [Finset.union_empty] using Machine.PoolExitsN.step next tail

end SSA.CASCounterPair.Proofs
