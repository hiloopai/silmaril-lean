module

public import Silmaril.SSA.CASCounterTermination.Defs
public import Silmaril.SSA.CASCounterTermination.Comparison.Thms
import Silmaril.Proofs.SSA.CASCounterTermination.Counter

/-! Silmaril's total-correctness result for Neel Krishnaswami's
`SSA.RAV.Atomic.counterUse`. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.CASCounterTermination

open Nom RAV
variable {A : Type} [DecidableEq A]

/-- In particular the final history ends at value 2 and time `t + 2`. -/
theorem latest (V : RA.View A) (l : A) (t : ℕ) (ht : 0 < t) (k : ℕ) :
    let h := history V l t ht k
    h.Chain ∧ h.lastTs = t + k ∧ h.last = (.num k, V.set l (t + k)) :=
  Proofs.latest V l t ht k

variable [Infinite A] {m n : Mem A} {V U : RA.View A} {B : Finset A} {x : Val A} {k : ℕ}

/-- No legal schedule of this closed RA program faults, deadlocks or diverges.
There is no chain, initial currency or fairness hypothesis. -/
theorem total (m : Mem A) (V : RA.View A) :
    ¬ RPoolFaults (Atomic.mach A) (initial V) m ∧
    ¬ RPoolDeadlocks9BA (Atomic.mach A) (initial V) m ∧
    ¬ RPoolDiverges (Atomic.mach A) (initial V) m :=
  Proofs.total m V

/-- Four steps exactly. Every fresh name and positive starting time can occur. -/
theorem exitsN_iff :
    RPoolExitsN9BA (Atomic.mach A) k (initial V) m B x U n ↔ k = 4 ∧ Outcome m V B x U n :=
  Proofs.exitsN_iff

/-- The same concrete postcondition for the release's view-carrying exits. -/
theorem exitsV_iff :
    RPoolExitsV (Atomic.mach A) (initial V) m B x U n ↔ Outcome m V B x U n :=
  Proofs.exitsV_iff

/-- Forget only the final view, retaining the result, binder and final memory. -/
theorem exits_iff :
    RPoolExits (Atomic.mach A) (initial V) m B x n ↔ ∃ U, Outcome m V B x U n :=
  ⟨fun h => h.exitsV.imp fun _ r => exitsV_iff.1 r, fun ⟨_, h⟩ => (exitsV_iff.2 h).exits⟩

/-- The fresh cell reads 2 in the heap of last values. Every other
location keeps its entire original history. -/
theorem Outcome.heap (h : Outcome m V B x U n) :
    x = .num 1 ∧ ∃ l, B = {l} ∧ l ∉ supp m ∧ l ∉ supp V ∧ m.val l = none ∧
      (erase n).val l = some (.num 2) ∧ ∀ a ≠ l, n.val a = m.val a :=
  Proofs.heap h

/-- The scheduler observes these exits modulo renaming of private names.
There is no divergence outcome. -/
theorem outcomes (m : Mem A) (V : RA.View A) :
    outR (Atomic.mach A) (initial V) m =
      some {o | ∃ B x U n, Outcome m V B x U n ∧ o = some (Res.mk B (x, n))} :=
  Proofs.outcomes m V

/-- A returning execution from *every* input, with initial counter timestamp 1. -/
theorem returns (m : Mem A) (V : RA.View A) :
    ∃ l, l ∉ supp m ∧ l ∉ supp V ∧
      RPoolExitsV (Atomic.mach A) (initial V) m {l} (.num 1) (V.set l 3)
        (m.insert l ⟨history V l 1 Nat.zero_lt_one 2⟩) :=
  Proofs.returns m V

end SSA.CASCounterTermination
