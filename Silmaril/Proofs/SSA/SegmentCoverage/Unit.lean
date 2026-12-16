module

public import Silmaril.SSA.SegmentCoverage.Defs

/-! # What waiting before a continuation adds -/

public section

namespace Silmaril.SSA.SegmentCoverage.Proofs

theorem left_unit_iff {X Y : Type} (x : X) (k : X → OneFrame Y) (hk : Conditions (k x)) :
    bind (ret x) k = k x ↔ (k x).infinite := by
  constructor
  · intro eq
    rw [← eq]
    exact Or.inl trivial
  · intro inf
    apply OneFrame.ext
    · funext n y
      apply propext
      constructor
      · rintro ⟨j, d, a, rfl, e, h⟩
        change a = x at e
        subst a
        exact hk.extendExit (Nat.le_add_left d j) h
      · exact fun h => ⟨0, n, x, Nat.zero_add n, rfl, h⟩
    · funext n
      apply propext
      constructor
      · rintro (h | ⟨j, d, a, rfl, e, h⟩)
        · exact h.elim
        · change a = x at e
          subst a
          exact hk.startDiv (Nat.le_add_left d j) h
      · exact fun h => .inr ⟨0, n, x, Nat.zero_add n, rfl, h⟩
    · funext n
      exact propext ⟨fun _ => hk.prefixInfinite inf n, fun _ => Or.inl trivial⟩
    · exact propext ⟨fun _ => inf, fun _ => Or.inl trivial⟩

end Silmaril.SSA.SegmentCoverage.Proofs
