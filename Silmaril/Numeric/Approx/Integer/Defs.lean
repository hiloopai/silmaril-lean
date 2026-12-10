module

public import Silmaril.Numeric.Approx.Core.Defs

/-! Integer images, maximal runs from zero and finite conversion observations. -/

@[expose] public section

namespace Silmaril.Numeric.Approx

/-- Storage exactness only concerns the image of the interpretation. -/
def ExactInt (α : Type*) [GeneralView α] (z : ℤ) : Prop :=
  Representable α (Value.finite z)

/-- Unit steps are available on both sides of an exact integer. -/
def NeighborExact (α : Type*) [GeneralView α] (z : ℤ) : Prop :=
  ExactInt α z ∧ ExactInt α (z - 1) ∧ ExactInt α (z + 1)

/-- Inclusive length of a maximal run from zero. A finite run ends at the
first gap, even if the predicate holds again later. -/
def IntRun (p : ℕ → Prop) (r : WithTop ℕ) : Prop :=
  ∀ n : ℕ, (∀ k ≤ n, p k) ↔ (n : WithTop ℕ) ≤ r

/-- The two magnitudes describe the inclusive endpoints -lo and hi.
Either side can be unbounded. Both runs include zero. -/
def ExactIntRange (α : Type*) [GeneralView α] (lo hi : WithTop ℕ) : Prop :=
  IntRun (fun n => ExactInt α (-(n : ℤ))) lo ∧ IntRun (fun n => ExactInt α n) hi

variable {α : Type*} [GeneralView α]

/-- The caller fixes the rounding/overflow policy in c. Failure remains
distinct from all successful observations, including infinities and NaN. -/
noncomputable def observeInt (c : ℤ → Option α) (z : ℤ) : Option Value :=
  (c z).map toValue

def RoundTrips (c : ℤ → Option α) (z : ℤ) : Prop :=
  observeInt c z = some (Value.finite z)

/-- Distinct integers with the same successful finite observation. -/
def IntCollision (c : ℤ → Option α) (a b : ℤ) : Prop :=
  a ≠ b ∧ ∃ r : ℝ, observeInt c a = some (Value.finite r) ∧
    observeInt c b = some (Value.finite r)

/-- Require a finite output as well as uniqueness against every integer input. -/
def CollisionFree (c : ℤ → Option α) (a : ℤ) : Prop :=
  (∃ r : ℝ, observeInt c a = some (Value.finite r)) ∧
    ∀ b, observeInt c b = observeInt c a → b = a

/-- An integer embedding preserves every value. Injectivity follows. -/
def IntEmbedding (e : ℤ → α) : Prop :=
  ∀ z, toValue (e z) = Value.finite z

end Silmaril.Numeric.Approx
