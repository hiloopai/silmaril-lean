module

public import Silmaril.SSA.ResumptionModel.Obstruction.Defs
import Silmaril.Proofs.SSA.ResumptionModel.Obstruction

/-! # Why unrestricted subsets obstruct finality, even with names -/

public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 P L Fml X Y : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 Fml] [Nominal 𝔸 X] [Nominal 𝔸 Y]
  (E : Seg.NEnv 𝔸 P L)

/-- Arbitrary subsets of name-free results survive waiting on both sides. -/
theorem powerset_segments (p : P) :
    Nonempty (Set (Static 𝔸 Y) ↪ {s : (Seg.segN 𝔸 E).T Y // Invariant E s}) :=
  Proofs.powerset_segments E p

/-- Name-free states cannot cover this layer. -/
theorem misses_invariant (p : P) (v : Static 𝔸 Fml) (b : Transition Fml X Y E) :
    ∃ s : (Seg.segN 𝔸 E).T (Head 𝔸 Fml X Y), Invariant E s ∧ ∀ y : Static 𝔸 Y, b y.1 ≠ s :=
  Proofs.misses_invariant E p v b

/-- The obstruction to `segment_final` when the bound is removed. -/
theorem no_unbounded_final (p : P) (v : Static 𝔸 Fml) (b : Transition Fml X Y E)
    (hb : Covariant E b) :
    ¬ (∀ (Z : Type u) [Nominal 𝔸 Z] (a : Transition Fml X Z E),
      Covariant E a → ∃! f : Arrow 𝔸 Z Y, SegmentHom E a b f) :=
  Proofs.no_unbounded_final E p v b hb

end Silmaril.SSA.ResumptionModel
