module

public import Silmaril.Machine.MemInterface.V2.Restrict.Defs
public import Silmaril.Machine.MemInterface.V2.StepCat.Thms
public import Silmaril.Machine.MemInterface.V2.MonadImpl.Thms
public import Silmaril.Machine.MemInterface.Thms
public import Mathlib.CategoryTheory.NatIso

/-!
# Coherence of restriction functors

## Step-model coherence (definitional)

For `StepModel`, restriction along `𝟙 I` and along composites is
definitionally equal to the identity and composite restriction, so
`restrictFunctor (𝟙 I) = 𝟭 _` and
`restrictFunctor (φ ≫ ψ) = restrictFunctor ψ ⋙ restrictFunctor φ`.

## Monadic-implementation coherence (propositional)

For `MonadImpl`, restriction along `𝟙 I` agrees with the original
implementation up to `id_map`, and restriction along `φ ≫ ψ` agrees with
the composite restriction up to `comp_map`.  These are stated as perform-level
equalities (rather than strict object equalities) because the monad laws are
not definitional.

## `perform` naturality

For the monadic case, the restriction functor acts by composing `perform`
with the command translation and reply mapping.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2

open CategoryTheory MemInterface

/-! ## Step-model coherence -/

namespace StepCat

variable {I J K : Interface}

@[simp]
theorem restrict_id (M : StepModel I) : restrict (𝟙 I) M = M := rfl

@[simp]
theorem restrict_comp (φ : I ⟶ J) (ψ : J ⟶ K) (M : StepModel K) :
    restrict (φ ≫ ψ) M = restrict φ (restrict ψ M) := rfl

/-- `restrictFunctor (𝟙 I) = 𝟭 (StepModel I)`. -/
theorem restrictFunctor_id :
    restrictFunctor (𝟙 I) = 𝟭 (StepModel I) := by
  apply Functor.hext (fun _ => rfl)
  intro M N f; exact heq_of_eq (StepHom.ext rfl)

/-- `restrictFunctor (φ ≫ ψ) = restrictFunctor ψ ⋙ restrictFunctor φ`. -/
theorem restrictFunctor_comp (φ : I ⟶ J) (ψ : J ⟶ K) :
    restrictFunctor (φ ≫ ψ) = restrictFunctor ψ ⋙ restrictFunctor φ := by
  apply Functor.hext (fun _ => rfl)
  intro M N f; exact heq_of_eq (StepHom.ext rfl)

/-- The step function of a restricted model (definitional). -/
@[simp]
theorem restrict_step (φ : I ⟶ J) (M : StepModel J) (s : M.State) (c : I.Cmd) :
    (restrict φ M).step s c =
      let (r, s') := M.step s (φ.cmdMap c)
      (φ.replyMap c r, s') := rfl

end StepCat

/-! ## Monadic-implementation perform coherence -/

namespace MonadImpl

variable {I J K : Interface}

/-- Restricting along `𝟙 I` gives the same `perform` as the original. -/
theorem restrict_id_perform (A : MonadImpl I) (c : I.Cmd) :
    (restrict (𝟙 I) A).perform c = A.perform c := by
  simp only [restrict, Interface.id_cmdMap, Interface.id_replyMap]
  let _ := A.instMonad; let _ := A.instLawful
  simp

/-- Restricting along `φ ≫ ψ` has the same `perform` as restricting along
`ψ` then `φ`. -/
theorem restrict_comp_perform (φ : I ⟶ J) (ψ : J ⟶ K) (A : MonadImpl K) (c : I.Cmd) :
    (restrict (φ ≫ ψ) A).perform c = (restrict φ (restrict ψ A)).perform c := by
  simp only [restrict, Interface.comp_cmdMap, Interface.comp_replyMap]
  let _ := A.instMonad; let _ := A.instLawful
  simp

/-- A morphism `f : A ⟶ B` induces a morphism `restrict φ A ⟶ restrict φ B`
with the same underlying map. -/
@[simp]
theorem restrictHom_map (φ : I ⟶ J) {A B : MonadImpl J} (f : ImplHom A B) (R : Type) :
    (restrictHom φ f).map R = f.map R := rfl

/-! ## Natural isomorphisms -/

/-- `restrictFunctor (𝟙 I)` is naturally isomorphic to the identity functor.

The component at `A` has underlying map `id`; the nontrivial direction is the
`perform_comm` proof which uses `bind_pure_comp` / `id_map`. -/
def restrictFunctor_id_natIso {I : Interface} :
    MonadImpl.restrictFunctor (𝟙 I) ≅ 𝟭 (MonadImpl I) :=
  NatIso.ofComponents
    (fun A =>
      { hom :=
          { map             := fun _ x => x
            isMonadMorphism := { pure_comm := fun _ => rfl
                                 bind_comm := fun _ _ => rfl }
            perform_comm    := fun c => by
              simp only [restrictFunctor, restrictHom, restrict,
                         Interface.id_cmdMap, Interface.id_replyMap]
              let _ := A.instMonad; let _ := A.instLawful
              simp }
        inv :=
          { map             := fun _ x => x
            isMonadMorphism := { pure_comm := fun _ => rfl
                                 bind_comm := fun _ _ => rfl }
            perform_comm    := fun c => by
              simp only [restrictFunctor, restrictHom, restrict,
                         Interface.id_cmdMap, Interface.id_replyMap]
              let _ := A.instMonad; let _ := A.instLawful
              simp }
        hom_inv_id := ImplHom.ext (fun _ => rfl)
        inv_hom_id := ImplHom.ext (fun _ => rfl) })
    (fun _ => ImplHom.ext (fun _ => rfl))

/-- `restrictFunctor (φ ≫ ψ)` is naturally isomorphic to
`restrictFunctor ψ ⋙ restrictFunctor φ`.

The underlying map at every component is `id`; the `perform_comm` proof uses
`bind_assoc` / `pure_bind`. -/
def restrictFunctor_comp_natIso {I J K : Interface} (φ : I ⟶ J) (ψ : J ⟶ K) :
    MonadImpl.restrictFunctor (φ ≫ ψ) ≅
      MonadImpl.restrictFunctor ψ ⋙ MonadImpl.restrictFunctor φ :=
  NatIso.ofComponents
    (fun A =>
      { hom :=
          { map             := fun _ x => x
            isMonadMorphism := { pure_comm := fun _ => rfl
                                 bind_comm := fun _ _ => rfl }
            perform_comm    := fun c => by
              simp only [restrictFunctor, restrictHom, restrict,
                         Interface.comp_cmdMap, Interface.comp_replyMap,
                         Functor.comp_obj, Functor.comp_map]
              let _ := A.instMonad; let _ := A.instLawful
              simp }
        inv :=
          { map             := fun _ x => x
            isMonadMorphism := { pure_comm := fun _ => rfl
                                 bind_comm := fun _ _ => rfl }
            perform_comm    := fun c => by
              simp only [restrictFunctor, restrictHom, restrict,
                         Interface.comp_cmdMap, Interface.comp_replyMap,
                         Functor.comp_obj, Functor.comp_map]
              let _ := A.instMonad; let _ := A.instLawful
              simp }
        hom_inv_id := ImplHom.ext (fun _ => rfl)
        inv_hom_id := ImplHom.ext (fun _ => rfl) })
    (fun _ => ImplHom.ext (fun _ => rfl))

end MonadImpl

end Silmaril.Machine.MemInterface.V2
