module

public import Silmaril.SSA.HeapSlice.Boolean

/-! # Separating conjunction as an image, after Neel Krishnaswami (§2.6) -/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA _root_.SSA.Nom CategoryTheory

variable {A W : Type} [Nominal A W] {X Y : Family A W}

/-- Tensor equivariant subsets by restricting both entries. -/
def Predicate.tensor (R : Split A W) (P : Predicate X) (Q : Predicate Y) : Predicate (R.tensor X Y) where
  holds p := P p.fst ∧ Q p.snd
  rename π _ h := ⟨P.rename π _ h.1, Q.rename π _ h.2⟩

/-- The tensor of the inclusions has exactly the indicated image. -/
theorem Predicate.range_tensor (R : Split A W) (P : Predicate X) (Q : Predicate Y) :
    Predicate.range (R.map P.incl Q.incl) = P.tensor R Q := by
  refine Predicate.ext fun p => ⟨fun ⟨t, h⟩ => h ▸ ⟨t.fst.property, t.snd.property⟩, ?_⟩
  exact fun h => ⟨⟨⟨p.fst, h.1⟩, ⟨p.snd, h.2⟩, p.fp, p.join⟩, rfl⟩

/-- A global proposition is an invariant set of footprints. -/
abbrev Assertion (A W : Type) [Nominal A W] := Predicate (base A W)

namespace Split
variable (R : Split A W) (P Q : Assertion A W)

/-- Take the image of the tensor under the unique map to the terminal object. -/
def star : Assertion A W := (P.tensor R Q).image (footprint _)

theorem star_iff (w : W) :
    R.star P Q w ↔ ∃ h g, P h ∧ Q g ∧ R.rel h g w := by
  constructor
  · rintro ⟨p, ⟨a, b⟩, rfl⟩; exact ⟨p.fst, p.snd, a, b, p.join⟩
  · rintro ⟨h, g, a, b, j⟩; exact ⟨⟨h, g, w, j⟩, ⟨a, b⟩, rfl⟩

/-- The residual on propositions quantifies over compatible frames. -/
def residual : Assertion A W where
  holds h := ∀ g w : W, P g → R.rel h g w → Q w
  rename π h k g w p j := by
    have h' : R.rel h (π⁻¹ • g) (π⁻¹ • w) := by simpa using R.rename π⁻¹ j
    exact (Q.smul_iff π⁻¹ w).mp (k _ _ (P.rename π⁻¹ _ p) h')

theorem star_le_iff (T : Assertion A W) : R.star T P ≤ Q ↔ T ≤ R.residual P Q :=
  ⟨fun h t ht g w p j => h w ((R.star_iff ..).mpr ⟨t, g, ht, p, j⟩),
    fun h w k => by obtain ⟨t, g, ht, p, j⟩ := (R.star_iff ..).mp k; exact h t ht g w p j⟩

variable {R} (M : R.Monoid)

/-- The unit proposition holds of the empty resource only. -/
def Monoid.empty : Assertion A W where
  holds w := w = M.emp
  rename π _ h := h ▸ M.fixed π

end Split
end Silmaril.SSA.HeapSlice
