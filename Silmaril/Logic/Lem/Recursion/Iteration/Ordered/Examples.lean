module

public import Silmaril.Logic.Lem.Recursion.Iteration.Ordered.Thms
public import Mathlib.Data.ENat.Lattice

/-! # A monotone iteration with a fixed point and no finite return from zero -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Iteration.Examples
open Semantics.Domain.Parameterized

def advance : ℕ∞ →o ℕ∞ := ⟨(· + 1), fun _ _ h => add_le_add h le_rfl⟩
def count : Loop ℕ∞ := ⟨fun n => decide (n = ⊤), advance⟩

theorem prefixed_iff (n : ℕ∞) : advance n ≤ n ↔ n = ⊤ := by
  change n + 1 ≤ n ↔ n = ⊤
  by_cases e : n = ⊤
  · simp [e]
  · simp [ENat.add_one_le_iff e, e]

theorem grows : count.Grows id advance :=
  ⟨fun x => decide_eq_true_iff.trans (prefixed_iff x).symm,
    fun _ _ => (sup_eq_left.mpr le_self_add).symm⟩

theorem limit (x : ℕ∞) : lfp (seeded advance) x = ⊤ :=
  (prefixed_iff _).mp (le_sup_left.trans (OrderHom.curry (seeded advance) x).isLeastPrefixedPoint_lfp.prefixed)

theorem trace_top {x y : ℕ∞} (h : count.Trace x y) : x = ⊤ := by
  induction h with
  | done ok => exact of_decide_eq_true ok
  | more _ _ ih => exact (ENat.add_eq_top.mp ih).resolve_right ENat.one_ne_top

theorem never_reaches_limit (j : Nat) : count.bounded j 0 ≠ lfp (seeded advance) 0 := by
  intro eq
  obtain ⟨_, t⟩ := (grows.domain_iff 0).mpr ⟨j, eq⟩
  exact ENat.zero_ne_top (trace_top t)

end Silmaril.Logic.Lem.Recursion.Iteration.Examples
