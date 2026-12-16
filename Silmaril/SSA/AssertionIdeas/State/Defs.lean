module

public import Silmaril.SSA.AssertionIdeas.Abstract.Thms
public import Silmaril.SSA.AssertionIdeas.Guards

/-!
# Predicates on environments and observable heaps

The identity observation gives Neel Krishnaswami's full assertions.
Allowing an observation map also permits hidden state in abstract models.
-/

@[expose] public section
namespace Silmaril.SSA.AssertionIdeas.State

open Abstract AssertionPowerset CategoryTheory MonoidalCategory CartesianMonoidalCategory
universe u
variable {H S D A : Type u}

/-- The Boolean algebra of all assertions at a context. -/
def tests (H : Type u) : Tests (Type u) where
  Pred D := Set (D × H)
  pull u :=
    { toFun := fun p => {z | (u z.1, z.2) ∈ p}
      map_sup' := fun _ _ => rfl
      map_inf' := fun _ _ => rfl
      map_top' := rfl
      map_bot' := rfl }
  pull_id _ := rfl
  pull_comp _ _ _ := rfl
  ex p := {z | ∃ a, ((z.1, a), z.2) ∈ p}
  adj p q := ⟨fun h z m => h ⟨z.1.2, m⟩, fun h z ⟨a, m⟩ => h (a := ((z.1, a), z.2)) m⟩
  baseChange _ _ := rfl
  same u v := {z | u z.1 = v z.1}
  same_refl _ := Set.ext fun _ => iff_true_intro rfl
  same_pull _ _ _ := rfl
  subst u v p := Set.ext fun z => by
    change u z.1 = v z.1 ∧ (u z.1, z.2) ∈ p ↔ u z.1 = v z.1 ∧ (v z.1, z.2) ∈ p
    exact and_congr_right fun h => by rw [h]

/-- Rejecting an entry suppresses the computation, including its faults. -/
noncomputable def act (view : S → H) (p : Set (D × H)) (f : D → Beh S A) : D → Beh S A :=
  fun d => Ghost.guard {s | (d, view s) ∈ p} (f d)

end Silmaril.SSA.AssertionIdeas.State
