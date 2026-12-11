module

public import Silmaril.Numeric.Expansion.Predicate.Packed.Defs
public import Silmaril.Numeric.Expansion.Predicate.Thms
public import Silmaril.Numeric.Expansion.Filter.Packed.Thms
import Silmaril.Proofs.Numeric.Expansion.Predicate.Packed.Enclosure
import Silmaril.Proofs.Numeric.Expansion.Predicate.Packed.Correctness

/-! # Correctness of binary64 orientation with a packed first-stage filter -/

public section

namespace Silmaril.Numeric.Expansion.Predicate.Packed

open Silmaril.Numeric.Expansion.Filter (value Finite)
open Filter.Packed (u v)

theorem ccwerrboundA_value : value ccwerrboundA = (3 + 16 * u) * u :=
  Proofs.Numeric.Expansion.Predicate.Packed.ccwerrboundA_value

/-- The threshold accounts for both rounds in its computation. The final
subtraction contributes a term proportional to the rounded center. -/
theorem enclosure {a b c : Point64} (ha : a.Finite) (hb : b.Finite) (hc : c.Finite)
    {e : Estimate} (he : estimate? a b c = some e) :
    Finite e.center ∧ Finite e.threshold ∧ 0 ≤ value e.threshold ∧
      |determinant a b c - value e.center| ≤ (1 - v) * value e.threshold + v * |value e.center| :=
  Proofs.Numeric.Expansion.Predicate.Packed.enclosure ha hb hc he

theorem filter_sound : Sound filter? :=
  Proofs.Numeric.Expansion.Predicate.Packed.filter_sound

theorem orient2dWith_spec {refine : Refinement .binary64} (hr : Sound refine) (a b c : Point64) :
    (orient2dWith refine a b c).map Answer.sign =
      if a.Finite ∧ b.Finite ∧ c.Finite then some (orientation a b c) else none :=
  Proofs.Numeric.Expansion.Predicate.Packed.orient2dWith_spec hr a b c

theorem orient2dWith_path (refine : Refinement .binary64) (a b c : Point64) :
    (orient2dWith refine a b c).map Answer.path =
      if a.Finite ∧ b.Finite ∧ c.Finite then
        if (filter? a b c).isSome then some .filter
        else if (refine a b c).isSome then some .refinement else some .exact
      else none :=
  Proofs.Numeric.Expansion.Predicate.Packed.orient2dWith_path refine a b c

/-- Total sign contract. Guard failure, cancellation and degeneracy require no assumptions. -/
theorem orient2d_spec (a b c : Point64) :
    (orient2d a b c).map Answer.sign =
      if a.Finite ∧ b.Finite ∧ c.Finite then some (orientation a b c) else none :=
  orient2dWith_spec (refine := fun _ _ _ => none) (by simp [Sound]) a b c

/-- A zero sign from the default decision always comes from the exact fallback. -/
theorem collinear_iff (a b c : Point64) (ha : a.Finite) (hb : b.Finite) (hc : c.Finite) :
    orient2d a b c = some ⟨.eq, .exact⟩ ↔ determinant a b c = 0 :=
  Proofs.Numeric.Expansion.Predicate.Packed.collinear_iff a b c ha hb hc

end Silmaril.Numeric.Expansion.Predicate.Packed
