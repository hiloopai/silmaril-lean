module
public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Resort.Defs
import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Thms

namespace Silmaril.Proofs.Formats.Lemon.Normalization.Resort

open Silmaril.Formats.Lemon.Table (Grammar)
open Silmaril.Formats.Lemon.Table.Runtime.Normalization
open Silmaril.Formats.Lemon.Table.Runtime.Normalization.Resort
open Silmaril.Formats.Lemon.Semantics.Replay (Input)

public theorem before_trans {a b c : Rank} (ab : a.Before b) (bc : b.Before c) :
    a.Before c := by
  simp only [Rank.Before] at ab bc ⊢
  rcases ab with hl | ⟨he, hs | ⟨hse, hr⟩⟩ <;>
    rcases bc with hl' | ⟨he', hs' | ⟨hse', hr'⟩⟩ <;> omega

private theorem covers {order : Order} {grammar : Grammar} {logical : Array (List LogicalCell)}
    {data : Input} {count position : Nat} (inside : position < logical.size)
    (bound : position < 32 * count) (checked : order.checkBlocks grammar logical data count = true) :
    order.checkPosition grammar logical data position = true := by
  induction count with
  | zero => omega
  | succ count ih =>
    obtain ⟨previous, current⟩ := Bool.and_eq_true_iff.mp checked
    by_cases prior : position < 32 * count
    · exact ih prior previous
    · have member : position ∈ List.range' (32 * count) 32 :=
        List.mem_range'.mpr ⟨position - 32 * count, by omega, by omega⟩
      simpa only [Order.checkPosition, inside, ↓reduceIte] using List.all_eq_true.mp current position member

public theorem of_check {order : Order} {grammar : Grammar} {logical : Array (List LogicalCell)}
    {data : Input} {count : Nat} (shape : order.checkShape grammar logical = true)
    (covered : logical.size ≤ 32 * count)
    (checked : order.checkBlocks grammar logical data count = true) :
    Exact order grammar logical data := by
  simp only [Order.checkShape, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq] at shape
  obtain ⟨⟨⟨original, sorted⟩, retained⟩, stop⟩ := shape
  have position (i : Nat) (bound : i < logical.size) :=
    covers bound (Nat.lt_of_lt_of_le bound covered) checked
  simp only [Order.checkPosition, Order.checkPositionUsing, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at position
  refine ⟨StateOrder.Exact.of_checks original (fun i h => (position i h).1.1.1.1),
    StateOrder.Exact.of_checks sorted (fun i h => (position i h).1.1.1.2),
    retained, ?_, fun i h => (position i h).1.1.2, ?_, stop⟩
  · intro i nonzero bound
    exact (position i bound).2.resolve_left (by omega)
  · intro i bound past
    exact (position i bound).1.2.resolve_left (by omega)

public theorem before_of_lt {order : Order} {grammar : Grammar} {logical : Array (List LogicalCell)}
    {data : Input} (exactOrder : Exact order grammar logical data) {i j : Nat}
    (positive : 0 < i) (lt : i < j) (inside : j < logical.size) :
    order.before grammar logical i j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have adjacent := exactOrder.ordered (j + 1) (by omega) inside
    have edge : order.before grammar logical j (j + 1) := by simpa using adjacent
    by_cases equal : i = j
    · simpa [equal] using edge
    · exact before_trans (ih (by omega) (by omega)) edge

public theorem cutoff_eq {order : Order} {grammar : Grammar} {logical : Array (List LogicalCell)}
    {data : Input} (checked : Exact order grammar logical data) :
    cutoff (order.auto grammar logical) logical.size = order.retained.size := by
  have positive := checked.retained.1
  have fold (remaining : Nat) (lower : order.retained.size ≤ remaining)
      (upper : remaining ≤ logical.size) :
      cutoff (order.auto grammar logical) remaining = order.retained.size := by
    induction remaining with
    | zero => omega
    | succ n ih =>
      by_cases empty : n = 0
      · subst n
        have equal : order.retained.size = 1 := by omega
        simp [cutoff, equal]
      · rw [cutoff, ite_eq_right empty]
        by_cases endOfSuffix : n + 1 = order.retained.size
        · have stop := checked.stop.resolve_left (by omega)
          have index : order.retained.size - 1 = n := by omega
          rw [index] at stop
          have noAuto : (order.auto grammar logical n).isSome = false := by
            cases h : order.auto grammar logical n <;> simp_all
          simp [noAuto, endOfSuffix]
        · rw [ite_eq_left (checked.removed n (by omega) (by omega))]
          exact ih (by omega) (by omega)
  exact fold logical.size checked.retained.2.1 (Nat.le_refl _)

end Silmaril.Proofs.Formats.Lemon.Normalization.Resort
