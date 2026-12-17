module

public import Silmaril.SSA.KrishnaswamiSysSeq.MarkedSeq.Defs
import Silmaril.Proofs.SSA.KrishnaswamiSysSeq.MarkedSeq

/-!
# Working with a fixed marked run

These are Silmaril's extensions to Neel Krishnaswami's sequence theorem.
-/

public section

namespace SSA.Sys

variable {St : Type*} {S : Sys St} {s : St}

/-- Each position starts a run with infinitely many marked moves. -/
theorem MarkedSeq.inf (r : S.MarkedSeq s) (i : ℕ) : S.Inf (r.state i) :=
  Inf.of_seq r.tr r.cofinal i

/-- Package the author's sequence with its starting state and both run laws. -/
theorem inf_iff_markedSeq : S.Inf s ↔ Nonempty (S.MarkedSeq s) :=
  ⟨fun h => let ⟨f, h0, ht, hm⟩ := h.exists_seq; ⟨⟨f, h0, ht, hm⟩⟩,
   fun ⟨r⟩ => r.start ▸ r.inf 0⟩

/-- Every interval of the sequence is a finite run, including empty intervals. -/
theorem MarkedSeq.reach (r : S.MarkedSeq s) {i j : ℕ} (h : i ≤ j) :
    S.Reach (r.state i) (r.state j) := by
  induction h with
  | refl => exact Reach.refl _
  | @step j _ ih => exact ih.tail (r.tr j)

/-- Exactly `n` transitions to a mark with an infinite continuation is
equivalent to a sequence marked at index `n`. Earlier marks are allowed. -/
theorem near_iff_markedSeq (n : ℕ) :
    S.Near n s ↔ ∃ r : S.MarkedSeq s, r.marked n :=
  Proofs.near_iff_markedSeq n

/-- Read an exact distance on the chosen sequence, starting at index `i`. -/
theorem MarkedSeq.near (r : S.MarkedSeq s) {i k : ℕ} (hm : r.marked (i + k)) :
    S.Near k (r.state i) :=
  (near_iff_markedSeq k).2 ⟨r.drop i, hm⟩

variable {St' : Type*} {V : Sys St'} {R : St → St' → Prop} {v : St'}

/-- Lift the given sequence through a one-transition simulation. All states
remain related and every source mark is available at the same target index. -/
theorem Sim.lift_markedSeq (h : Sim S V R) (hR : R s v) (r : S.MarkedSeq s) :
    ∃ q : V.MarkedSeq v, (∀ i, R (r.state i) (q.state i)) ∧
      ∀ i, r.marked i → q.marked i :=
  Proofs.lift_markedSeq h hR r

/-- A simulation preserves the distance to a specified mark. -/
theorem Sim.near (h : Sim S V R) (hR : R s v) {n : ℕ} (hn : S.Near n s) : V.Near n v := by
  obtain ⟨r, hm⟩ := (near_iff_markedSeq n).1 hn
  obtain ⟨q, _, hq⟩ := h.lift_markedSeq hR r
  exact (near_iff_markedSeq n).2 ⟨q, hq n hm⟩

end SSA.Sys
