module

public import Silmaril.Numeric.Expansion.Integration.Packed.Linear.Compose.Defs
public import Silmaril.Numeric.Expansion.Integration.Packed.Linear.Thms
public import Silmaril.Numeric.Expansion.Linear.Scale.Thms
import Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear.Compose.Arithmetic

/-! Exact values, size bounds and the invariant for chaining without shape scans. -/

public section

namespace Silmaril.Numeric.Expansion.Integration.Packed.Linear.Compose

open Ieee754
open Expansion.Linear (Shape nonadjacent_strong)
open Expansion.Linear.Scale (Backend)

variable {o : Ops Binary64} {xs ys zs : List Binary64} {a : Binary64}

theorem input_iff : input? xs = some ys ↔ Nonadjacent xs ∧ xs = ys := by
  unfold input?
  split <;> simp_all [Nonadjacent, ← Expansion.Linear.valid_iff]

theorem reusable (h : Nonadjacent xs) : input? xs = some xs ∧ Shape ops bands .strong xs :=
  ⟨input_iff.mpr ⟨h, rfl⟩, nonadjacent_strong h⟩

theorem sum_strong_spec (hx : Shape ops bands .strong xs) (hy : Shape ops bands .strong ys)
    (h : sum? xs ys = some zs) :
    value ops zs = value ops xs + value ops ys ∧ zs.length ≤ xs.length + ys.length ∧ Nonadjacent zs :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.Compose.sum_strong_spec hx hy h

theorem sum_spec (hx : Nonadjacent xs) (hy : Nonadjacent ys) (h : sum? xs ys = some zs) :
    value ops zs = value ops xs + value ops ys ∧ zs.length ≤ xs.length + ys.length ∧ Nonadjacent zs :=
  sum_strong_spec (nonadjacent_strong hx) (nonadjacent_strong hy) h

/-- Instantiate with `Scale.split_backend` or `Scale.fused_backend`. -/
theorem scale_spec (b : Backend o) (hx : Nonadjacent xs) (h : scale? o xs a = some zs) :
    value ops zs = value ops xs * ops.val a ∧ zs.length ≤ 2 * xs.length ∧ Nonadjacent zs :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.Compose.scale_spec b hx h

theorem product_finite (h : product? o xs ys = some zs) : ∀ y ∈ ys, Finite y :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.Compose.product_finite h

/-- Only the left list needs shape. Each right-hand word is checked as a scalar. -/
theorem product_spec (b : Backend o) (hx : Nonadjacent xs) (h : product? o xs ys = some zs) :
    value ops zs = value ops xs * value ops ys ∧ zs.length ≤ 2 * xs.length * ys.length ∧
      Nonadjacent zs :=
  Proofs.Numeric.Expansion.Integration.Packed.Linear.Compose.product_spec b hx h

/-- Substitute the proven value of any successful composition into the leading sign. -/
theorem sign_eq {t : ℚ} (hn : Nonadjacent zs) (hv : value ops zs = t) :
    sign zs = if t < 0 then .lt else if 0 < t then .gt else .eq := by
  rw [Packed.Linear.sign_eq hn, hv]

end Silmaril.Numeric.Expansion.Integration.Packed.Linear.Compose
