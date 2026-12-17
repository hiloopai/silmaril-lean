module

import Silmaril.SSA.RoundNames.Observation.Thms

/-! From unlabelled native steps to (N) for all times in a single run. -/

open SSA SSA.Nom SSA.Pool SSA.Pool.RoundNames
open scoped Pointwise ProdAlg

variable {A F X : Type} [DecidableEq A] [Infinite A] [Nominal A F] [Nominal A X]
  {sem : F → Set (SSA.Part A (Heap A) F)} {E : Pool.Env A (Heap A) F X}
  [MulAction (FinPerm A) E.Q]

-- The initial table may even contain w. There is no bound on how many
-- children may be forked, or on unmarked steps between two marks.
example (f : ℕ → Finset A × Cfg A (Std.asig A) (Heap A) F X × E.Q) (w : A)
    (steps : ∀ i, (sys (Std.mach A) sem E).tr (f i) (f (i+1)))
    (known : Known E (f 0).1 (f 0).2.1 (f 0).2.2)
    (safe : ∀ t, (sys (Std.mach A) sem E).Reach (f 0) t → ¬ LFault (Std.mach A) sem t.1 t.2.1)
    (global : w ∈ (f 0).1) (localPart : Apart w (f 0).2.1) :
    ∃ (B : ℕ → Finset A) (l : ℕ → MvLbl A (Heap A) F X),
      (∀ i, Tick (Std.mach A) sem (f i).2.1 (f (i+1)).2.1 (B i) (l i)) ∧
      ∀ n, w ∈ deposited (l n) → ∃ i < n, w ∈ (l i).given := by
  obtain ⟨B, l, witness⟩ := annotate_run Heap.w1 f known safe
  have facts (n) := witness n (fun i _ => steps i)
  refine ⟨B, l, fun i => (facts i).1, fun n leak => ?_⟩
  by_contra none
  have fresh (i) : w ∉ B i := fun h => Finset.disjoint_left.mp (facts i).2 h global
  exact (no_first_deposit (σ := fun i => (f i).2.1) Heap.w1 (fun a => (Std.localAct a).persAct)
    Std.noInvent localPart n (fun i _ => (facts i).1) (fun i _ => fresh i)
    (fun i lt has => none ⟨i, lt, has⟩)).2 leak
