module

public import Silmaril.SSA.CASCounterTermination.Comparison.Defs
import Silmaril.Proofs.SSA.CASCounterTermination.Cycles

/-! The same client of Neel Krishnaswami's *ssa-v2* on strong SC,
SC♭ and a heap with spurious failures. Divergence is existential.
The converse of each exit theorem constructs a returning execution. -/

public section
namespace SSA.CASCounterTermination

open Nom Silmaril.SSA.MixedSCBounds
variable {A : Type} [DecidableEq A] [Infinite A] {h g : Heap A}
    {B : Finset A} {x : Val A}

/-- Totality on strong SC by lifting bad runs through `MixedSCBounds.strong_below`. -/
theorem strong_total (h : Heap A) :
    ¬ (strong A).PoolFaults (St.init (program A)) h ∧
    ¬ (strong A).PoolDeadlocks (St.init (program A)) h ∧
    ¬ (strong A).PoolDiverges (St.init (program A)) h :=
  Proofs.strong_total h

/-- The original heap is extended at exactly one fresh name. -/
theorem strong_exits_iff :
    (strong A).PoolExits (St.init (program A)) h B x g ↔
      x = .num 1 ∧ ∃ l, B = {l} ∧ l ∉ supp h ∧ g = h.set l (.num 2) :=
  (Proofs.strong_moves h).exits

/-- At an allocated cell the only extra possibility is to return its current
value as a failed comparison. This adds a new reply only on a match. -/
theorem weak_cas {l : A} {y v : Val A} {b : Val A ⊕ PUnit.{1}} (e : h.val l = some v) :
    (weak A).ActStep ⟨.inr .cas, (l, x, y)⟩ h B b g ↔
      (strong A).ActStep ⟨.inr .cas, (l, x, y)⟩ h B b g ∨ (B = ∅ ∧ b = .inl v ∧ g = h) :=
  Proofs.weak_cas e

/-- Allowing equal-value failure leaves all returning outcomes unchanged. -/
theorem weak_exits_iff :
    (weak A).PoolExits (St.init (program A)) h B x g ↔
      x = .num 1 ∧ ∃ l, B = {l} ∧ l ∉ supp h ∧ g = h.set l (.num 2) :=
  (Proofs.weak_moves h).exits

/-- The first increment can fail forever at 0. -/
theorem weak_diverges (h : Heap A) : (weak A).PoolDiverges (St.init (program A)) h :=
  Proofs.weak_diverges h

/-- SC♭ stores the most recent value first. Only the fresh log changes. -/
theorem flat_exits_iff {w u : Logs A} :
    (flat A).PoolExits (St.init (program A)) w B x u ↔
      x = .num 1 ∧ ∃ l, B = {l} ∧ l ∉ supp w ∧ u = w.insert l ⟨⟨.num 2, [.num 1, .num 0]⟩⟩ :=
  (Proofs.flat_moves w).exits

/-- In SC♭ the second increment can cycle between mismatches returning 1 and 0. -/
theorem flat_diverges (w : Logs A) : (flat A).PoolDiverges (St.init (program A)) w :=
  Proofs.flat_diverges w

end SSA.CASCounterTermination
