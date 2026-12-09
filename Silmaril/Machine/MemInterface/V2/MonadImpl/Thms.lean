module

public import Silmaril.Machine.MemInterface.V2.MonadImpl.Defs
public import Silmaril.Machine.MemInterface.V2.StepCat.Defs

/-!
# Structural lemmas for the monadic-implementation category

These lemmas expose the definitional behaviour of identity and composition in
`MonadImplCat I`, and record that the `StepModel.toStateM` construction yields
a canonical `MonadImpl` object.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.MonadImpl

open CategoryTheory MemInterface

variable {I : Interface}

/-! ## Category lemmas -/

@[simp]
theorem id_map (A : MonadImpl I) {R} (a : A.Monad R) :
    (𝟙 A : A ⟶ A).map R a = a := rfl

@[simp]
theorem comp_map {A B C : MonadImpl I} (f : A ⟶ B) (g : B ⟶ C) {R} (a : A.Monad R) :
    (f ≫ g).map R a = g.map R (f.map R a) := rfl

@[simp]
theorem id_perform_comm (A : MonadImpl I) (c : I.Cmd) :
    (𝟙 A : A ⟶ A).map _ (A.perform c) = A.perform c := rfl

@[simp]
theorem comp_perform_comm {A B C : MonadImpl I} (f : A ⟶ B) (g : B ⟶ C) (c : I.Cmd) :
    (f ≫ g).map _ (A.perform c) = C.perform c := by
  simp [f.perform_comm, g.perform_comm]

/-! ## Step model as a monadic implementation -/

/-- A `StepModel M` gives a canonical `MonadImpl I` via the `StateM` monad.

The `perform` operation runs the step function and returns the reply,
threading the state through. -/
def ofStepModel {I : Interface} (M : StepCat.StepModel I) :
    MonadImpl I where
  Monad      := StateM M.State
  instMonad  := inferInstance
  instLawful := inferInstance
  perform    := M.toStateM

/-! ## Preservation of runs under morphisms -/

/-- A monad morphism `f : A ⟶ B` maps `A.perform c` to `B.perform c`. -/
theorem perform_map_eq {A B : MonadImpl I} (f : A ⟶ B) (c : I.Cmd) :
    f.map _ (A.perform c) = B.perform c :=
  f.perform_comm c

end Silmaril.Machine.MemInterface.V2.MonadImpl
