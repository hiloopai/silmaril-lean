module

public import Silmaril.Logic.Lem.Datatype.Source.FullSet.Thms

/-! # Two limits on free datatypes in the Lem backend tests

Source groups at rems-project/lem 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd.
The statements concern interpretations of the constructors, independently
of whether a reference printer emits the declarations.
-/

public section
namespace Silmaril.Logic.Lem.Datatype.Source.BackendTests

/-- In `tests/backends/coq_backend_skips.lem`, C2 distinguishes two
values. If C3 accepted every endofunction injectively, the carrier
could also contain all of its Boolean predicates. -/
theorem noFullC3 {C : Type*} (C2 : Bool → C) (C3 : (C → C) → C)
    (h : Function.Injective C2) : ¬Function.Injective C3 := by
  intro hc
  apply FullSet.noPredicateNode (fun k : (Unit × C) → Bool => C3 (fun x => C2 (k ((), x))))
  exact fun _ _ eq => funext fun ⟨⟨⟩, x⟩ => h (congrFun (hc eq) x)

/-- Fix the parameter of the final group in `tests/backends/coq_test.lem`.
Simultaneous induction for X = N of Y and Y = O of X leaves no point
for either carrier. Constructor injectivity is unnecessary. -/
theorem emptyXY {X Y : Type*} (N : Y → X) (O : X → Y)
    (ind : ∀ (P : X → Prop) (Q : Y → Prop),
      (∀ y, Q y → P (N y)) → (∀ x, P x → Q (O x)) → (∀ x, P x) ∧ (∀ y, Q y)) :
    ¬Nonempty X ∧ ¬Nonempty Y := by
  obtain ⟨hx, hy⟩ := ind (fun _ => False) (fun _ => False) (fun _ h => h) (fun _ h => h)
  exact ⟨fun ⟨x⟩ => hx x, fun ⟨y⟩ => hy y⟩

end Silmaril.Logic.Lem.Datatype.Source.BackendTests
