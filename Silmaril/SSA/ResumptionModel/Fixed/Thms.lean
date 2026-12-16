module

public import Silmaril.SSA.ResumptionModel.Fixed.Defs
import Silmaril.Proofs.SSA.ResumptionModel.Fixed

public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u

variable {𝔸 P L Fml X Y Z : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 Fml] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

theorem renames_map {π : FinPerm 𝔸} (f : Arrow 𝔸 X Y) {a b : Seg.NObs 𝔸 P L X}
    (h : Renames π a b) : Renames π (mapObs f a) (mapObs f b) :=
  Proofs.renames_map f h

variable (E : Seg.NEnv 𝔸 P L)

theorem segmentHom_iff (a : Transition Fml X Y E) (b : Transition Fml X Z E)
    (f : Arrow 𝔸 Y Z) : SegmentHom E a b f ↔ ∀ y p,
      (b (f y)).1.1 p = mapObs (Head.map f) ((a y).1.1 p) :=
  Proofs.segmentHom_iff E a b f

variable (Fml X)

/-- Finality among systems of bounded Krishnaswami segments. The structure
map and every input body take values in the original wait-fixed carrier. -/
theorem segment_final (K : Type u) :
    ∃ (Z : Type u) (_ : Nominal 𝔸 Z) (b : Transition Fml X Z E),
      Covariant E b ∧ EndBound K E b ∧
        ∀ (Y : Type u) [Nominal 𝔸 Y] (a : Transition Fml X Y E),
          Covariant E a → EndBound K E a → ∃! f : Arrow 𝔸 Y Z, SegmentHom E a b f :=
  Proofs.segment_final Fml X E K

end Silmaril.SSA.ResumptionModel
