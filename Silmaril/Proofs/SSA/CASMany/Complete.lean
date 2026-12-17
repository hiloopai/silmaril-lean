module

public import Silmaril.Proofs.SSA.CASMany.Done
public import Silmaril.Proofs.SSA.CASMany.Path

public section
namespace SSA.CASMany.Proofs

open RAV Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] {l : A} {t k : ℕ} {s : Finset (Thr A)}
    {c : Tally (Thr A)} {B : Finset A} {d e : Pool A × Views A} {m n frame : Mem A}
    {σ τ : Pool A} {h g : Heap A} {x : Val A} {rank : Thr A → ℕ}

private theorem full {sc : Bool} (r : Run sc (initial s) k c) (hs : Roster l s c σ) (stop : σ.Done x) :
    s.card ≤ k ∧ k - s.card ≤ s.card * (s.card - 1) / 2 ∧ c.pending = ∅ ∧ c.writes = s.card ∧
      Results s σ c.value ∧ x = .num (c.value Thr.main) := by
  obtain ⟨v, lo, hi⟩ := bound start r
  obtain ⟨emp, out⟩ := finished hs v stop
  obtain ⟨w, post⟩ := results hs v emp
  have len : k ≤ triangular s.card := by
    simpa [initial, Tally.budget] using (Nat.le_add_right k c.budget).trans hi
  refine ⟨by simpa [initial, w] using lo, ?_, emp, w, post, out⟩
  rw [← retries]
  exact Nat.sub_le_sub_right len _

variable [Infinite A]

theorem ra_complete (hs : RState l s t frame (initial s) d m) (p : RAPath A k d m B e n) (stop : e.1.Done x) :
    B = ∅ ∧ s.card ≤ k ∧ k - s.card ≤ s.card * (s.card - 1) / 2 ∧
      (∃ H, n = frame.insert l ⟨H⟩ ∧ Numbered l t s.card H) ∧
      ∃ rank, Results s e.1 rank ∧ x = .num (rank Thr.main) ∧
        ∀ i ∈ s, (e.2.view i).ts l = t + (rank i + 1) := by
  obtain ⟨empty, c, r, inv⟩ := ra_path hs start p
  obtain ⟨lo, hi, emp, w, post, out⟩ := full r inv.roster stop
  refine ⟨empty, lo, hi, w ▸ inv.memory, c.value, post, out, ?_⟩
  intro i mem
  simpa [Tally.offset, emp] using inv.clock i mem

theorem sc_complete (hs : Roster l s (initial s) σ) (p : SCPath A k σ (h.set l (.num 0)) B τ g)
    (stop : τ.Done x) :
    B = ∅ ∧ s.card ≤ k ∧ k - s.card ≤ s.card * (s.card - 1) / 2 ∧ g = h.set l (.num s.card) ∧
      ∃ rank, Results s τ rank ∧ x = .num (rank Thr.main) := by
  obtain ⟨empty, c, r, inv, mem⟩ := sc_path hs start p
  obtain ⟨lo, hi, _, w, post, out⟩ := full r inv stop
  exact ⟨empty, lo, hi, w ▸ mem, c.value, post, out⟩

theorem ra_sharp (hs : RState l s t frame (initial s) d m) (cover : ∀ j < s.card, ∃ i ∈ s, rank i = j) :
    ∃ e n, RAPath A (triangular s.card) d m ∅ e n ∧ Results s e.1 rank := by
  obtain ⟨c, r, emp, eq⟩ := sharp false cover
  obtain ⟨e, n, p, inv⟩ := ra_schedule hs start r
  exact ⟨e, n, p, rename_result (results inv.roster (bound start r).1 emp).2 eq⟩

theorem sc_sharp (h : Heap A) (hs : Roster l s (initial s) σ) (cover : ∀ j < s.card, ∃ i ∈ s, rank i = j) :
    ∃ τ, SCPath A (triangular s.card) σ (h.set l (.num 0)) ∅ τ (h.set l (.num s.card)) ∧ Results s τ rank := by
  obtain ⟨c, r, emp, eq⟩ := sharp true cover
  obtain ⟨τ, p, inv⟩ := sc_schedule h hs start r
  obtain ⟨w, post⟩ := results inv (bound start r).1 emp
  rw [w] at p
  exact ⟨τ, p, rename_result post eq⟩

end SSA.CASMany.Proofs
