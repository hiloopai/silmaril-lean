module

public import Silmaril.Numeric.Expansion.Linear.Scale.Defs
import Silmaril.Proofs.Numeric.Expansion.Linear.Scale.Backend
import Silmaril.Proofs.Numeric.Expansion.Linear.Scale.Shape
import Silmaril.Proofs.Numeric.Expansion.Linear.Scale.Pass
import Silmaril.Proofs.Numeric.Expansion.Linear.Scale.Counterexample

/-! Theorem 19 for zero-eliminated binary64 expansion scaling. -/

public section

namespace Silmaril.Numeric.Expansion.Linear.Scale

open Ieee754 Integration.Packed
open Integration.Packed.Linear (fastCore?)

variable {o : Ops Binary64} {f : Fast Binary64} {a q x : Binary64} {xs zs : List Binary64}

theorem split_backend : Backend ops :=
  Proofs.Numeric.Expansion.Linear.Scale.split_backend

theorem fused_backend : Backend fusedOps :=
  Proofs.Numeric.Expansion.Linear.Scale.fused_backend

theorem fast_ordered : Ordered fastCore? :=
  Proofs.Numeric.Expansion.Linear.Scale.fast_ordered

/-- Both signs of zero may be dropped anywhere in an otherwise ordered finite expansion. -/
theorem withoutZeros_spec (b : Backend o) (hf : ∀ x ∈ xs, Finite x) (hd : Disjoint o bands xs) :
    Normal o bands (withoutZeros xs) ∧ value o (withoutZeros xs) = value o xs :=
  Proofs.Numeric.Expansion.Linear.Scale.withoutZeros_spec b hf hd

/-- The input to the final rounding stays within the scaled upper bit boundary. -/
theorem step_bound {p t : Pair Binary64} (hx : val x ≠ 0)
    (hb : |val q| ≤ (2 : ℚ) ^ bands.low x * |val a|)
    (hp : Settled (val x * val a) p) (ht : Settled (val q + val p.lo) t) :
    |val p.hi + val t.hi| ≤ (2 : ℚ) ^ bands.high x * |val a| :=
  Proofs.Numeric.Expansion.Linear.Scale.step_bound hx hb hp ht

/-- Every fast call reached from a normal input satisfies the order precondition. -/
theorem ordered_steps (b : Backend o) (g : Ordered f)
    (hn : Normal o bands xs) : OrderedSteps o f a xs :=
  Proofs.Numeric.Expansion.Linear.Scale.ordered_steps b g hn

/-- A zero product in the middle of a padded list can violate order for either zero sign. -/
theorem order_at_zero {p t : Pair Binary64} (hz : val x * val a = 0)
    (hp : Settled (val x * val a) p) (ht : Settled (val q + val p.lo) t) :
    |val t.hi| ≤ |val p.hi| ↔ val q = 0 :=
  Proofs.Numeric.Expansion.Linear.Scale.order_at_zero hz hp ht

/-- No separation condition on the product stream and no output check. -/
theorem raw_normal (b : Backend o) (g : Ordered f)
    (hn : Normal o bands xs) (h : scaleRaw? o f xs a = some zs) : Normal o bands zs :=
  Proofs.Numeric.Expansion.Linear.Scale.raw_normal b g hn h

/-- A vacant bit between input components suffices to preserve nonadjacency. -/
theorem raw_nonadjacent (b : Backend o) (g : Ordered f)
    (hs : Shape o bands .nonadjacent xs) (h : scaleRaw? o f xs a = some zs) :
    Shape o bands .nonadjacent zs :=
  Proofs.Numeric.Expansion.Linear.Scale.raw_shape b g (by decide) hs h

/-- One unused significand bit in the scalar leaves a vacant bit between
output components, even when the normal input has touching bands. -/
theorem nonadjacent_of_short (b : Backend o) (g : Ordered f)
    (hn : Normal o bands xs) (ha : bands.high a ≤ bands.low a + 52)
    (h : scaleRaw? o f xs a = some zs) : Shape o bands .nonadjacent zs :=
  Proofs.Numeric.Expansion.Linear.Scale.nonadjacent_of_short b g hn ha h

theorem checked_eq_raw {k : Level} (b : Backend o) (g : Ordered f) (hk : k ≠ .strong)
    (hs : Shape o bands k xs) : Linear.scale? o f bands k xs a = scaleRaw? o f xs a :=
  Proofs.Numeric.Expansion.Linear.Scale.checked_eq_raw b g hk hs

/-- Removing the order test preserves the entire result, including failure. -/
theorem run_eq_raw (b : Backend o) (g : Ordered f) (ha : Finite a) (hn : Normal o bands xs) :
    run? o f xs a = scaleRaw? o f xs a :=
  Proofs.Numeric.Expansion.Linear.Scale.run_eq_raw b g ha hn

theorem run_spec (b : Backend o) (g : Ordered f) (h : run? o f xs a = some zs) :
    value o zs = value o xs * o.val a ∧ zs.length ≤ 2 * xs.length ∧ Normal o bands zs ∧
      (Shape o bands .nonadjacent xs → Shape o bands .nonadjacent zs) :=
  Proofs.Numeric.Expansion.Linear.Scale.run_spec b g h

/-- Bit-for-bit agreement even on invalid inputs, nonfinite scalars and range failures. -/
theorem dekker_eq_checked (xs : List Binary64) (a : Binary64) :
    dekker? xs a = Integration.Packed.Linear.scale? .normal xs a :=
  Proofs.Numeric.Expansion.Linear.Scale.run_eq_checked split_backend fast_ordered

theorem fused_eq_checked (xs : List Binary64) (a : Binary64) :
    fused? xs a = Integration.Packed.Linear.scaleFused? .normal xs a :=
  Proofs.Numeric.Expansion.Linear.Scale.run_eq_checked fused_backend fast_ordered

/-- Isolated one-bit adjacency alone does not suffice for mixed-sign scaling. -/
theorem strong_counterexample :
    ∃ (xs zs : List Binary64) (a : Binary64), Shape ops bands .strong xs ∧
      scaleRaw? ops fastCore? xs a = some zs ∧ scaleRaw? fusedOps fastCore? xs a = some zs ∧
      ¬ Shape ops bands .strong zs :=
  Proofs.Numeric.Expansion.Linear.Scale.strong_counterexample

end Silmaril.Numeric.Expansion.Linear.Scale
