module

public import Silmaril.Machine.MemInterface.Defs
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic

/-!
# Monadic implementations of a dependent interface

## Typeclass `MonadInterface`

A **monadic implementation** of interface `I` over a monad `M` is given by a
`perform` operation that sends each command to a monadic computation returning
the reply.  We package this as the typeclass `MonadInterface I M`.

## Bundled category `MonadImplCat I`

For the category-theoretic restriction functors we need a bundled form.
`MonadImplCat I` is the category whose
- **objects** are `MonadImpl I` = bundled `(M : Type → Type, lawful monad, perform)`,
- **morphisms** `f : A ⟶ B` are **monad morphisms** `∀ R, A.Monad R → B.Monad R`
  that are compatible with `pure` and `bind` (in the `MonadMorphismProp` sense)
  and preserve the `perform` handler.

## Notes

- The bundled `MonadImpl I` lives in `Type 2` because it contains a
  `Type → Type` field; this is unavoidable for a universe-polymorphic category.
- Arbitrary state maps in `StepCat I` are **not** monad morphisms between the
  corresponding `StateM` interpretations (the state types differ); do not
  conflate the two categories.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.MonadImpl

open CategoryTheory MemInterface

/-! ## Typeclass -/

/-- A monadic implementation of interface `I` over monad `M`.

`perform c` is the monadic action that issues command `c` and returns the reply. -/
class MonadInterface (I : Interface) (M : Type → Type) [Monad M] : Type where
  /-- Issue a command and receive the reply inside the monad. -/
  perform : (c : I.Cmd) → M (I.Reply c)

/-! ## Bundled implementation -/

-- `structure MonadImpl` lives in module namespace `V2.MonadImpl`, so its full
-- name is `V2.MonadImpl.MonadImpl` (last segment duplicated).  The same applies
-- to every auto-generated field and to `toInstance` inside `namespace MonadImpl`.
-- Suppress the warning for the whole module with a file-level set_option.
set_option linter.dupNamespace false

/-- A bundled monadic implementation of interface `I`.

This is the object type of `MonadImplCat I`. -/
structure MonadImpl (I : Interface) : Type 2 where
  /-- The underlying monad functor. -/
  Monad : Type → Type
  /-- The `Monad` instance. -/
  instMonad : _root_.Monad Monad
  /-- The `LawfulMonad` instance. -/
  instLawful : @LawfulMonad Monad instMonad
  /-- The perform handler. -/
  perform : (c : I.Cmd) → Monad (I.Reply c)

namespace MonadImpl

variable {I : Interface}

/-- Extract a `MonadInterface` typeclass instance from a bundled `MonadImpl`. -/
@[reducible] def toInstance (A : MonadImpl I) : @MonadInterface I A.Monad A.instMonad :=
  @MonadInterface.mk I A.Monad A.instMonad A.perform

end MonadImpl

/-! ## Monad morphism predicate -/

/-- A family of functions `ε : ∀ R, M R → N R` is a **monad morphism** when it
preserves `pure` and `bind`. -/
structure IsMonadMorphism {M N : Type → Type}
    [instM : _root_.Monad M] [instN : _root_.Monad N]
    (ε : ∀ R, M R → N R) : Prop where
  /-- Preservation of `pure`. -/
  pure_comm  : ∀ {R} (a : R), ε R (pure a) = pure a
  /-- Preservation of `bind`. -/
  bind_comm  : ∀ {R S} (ma : M R) (f : R → M S),
                 ε S (bind ma f) = bind (ε R ma) (fun a => ε S (f a))

/-! ## Monad morphism helpers -/

/-- The identity natural transformation is a monad morphism. -/
protected theorem IsMonadMorphism.id
    {M : Type → Type} [instM : _root_.Monad M] :
    @IsMonadMorphism M M instM instM (fun _ a => a) :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- Composition of monad morphisms is a monad morphism. -/
protected theorem IsMonadMorphism.comp
    {M N P : Type → Type}
    [instM : _root_.Monad M] [instN : _root_.Monad N] [instP : _root_.Monad P]
    {f : ∀ R, M R → N R} {g : ∀ R, N R → P R}
    (hf : @IsMonadMorphism M N instM instN f)
    (hg : @IsMonadMorphism N P instN instP g) :
    @IsMonadMorphism M P instM instP (fun R a => g R (f R a)) :=
  ⟨fun {R} a =>
      Eq.trans (congrArg (g R) (hf.pure_comm a)) (hg.pure_comm a),
   fun {R S} ma mf =>
      Eq.trans (congrArg (g S) (hf.bind_comm ma mf))
        (hg.bind_comm (f R ma) (fun a => f S (mf a)))⟩

/-! ## Morphisms -/

/-- A morphism `A ⟶ B` in `MonadImplCat I` is a monad morphism from `A.Monad`
to `B.Monad` that preserves the perform handler. -/
structure ImplHom {I : Interface} (A B : MonadImpl I) : Type 1 where
  /-- The underlying natural transformation. -/
  map : ∀ R, A.Monad R → B.Monad R
  /-- `map` is a monad morphism. -/
  isMonadMorphism : @IsMonadMorphism A.Monad B.Monad A.instMonad B.instMonad map
  /-- `map` commutes with `perform`. -/
  perform_comm : ∀ (c : I.Cmd), map _ (A.perform c) = B.perform c

namespace ImplHom

/-- Extensionality for implementation morphisms. -/
theorem ext {I : Interface} {A B : MonadImpl I} {f g : ImplHom A B}
    (h : ∀ R, f.map R = g.map R) : f = g := by
  obtain ⟨map_f, mm_f, pc_f⟩ := f
  obtain ⟨map_g, mm_g, pc_g⟩ := g
  dsimp only at h
  have hmap : map_f = map_g := funext h
  subst hmap
  have hmm : mm_f = mm_g := proof_irrel _ _
  have hpc : pc_f = pc_g := proof_irrel _ _
  subst hmm; subst hpc
  rfl

end ImplHom

/-! ## Category instance -/

/-- The category of bundled monadic implementations of `I`.

- **Objects**: `MonadImpl I`
- **Morphisms**: monad morphisms preserving `perform`
- **Identity**: the identity natural transformation
- **Composition**: pointwise composition of natural transformations
-/
instance instCategory (I : Interface) : Category.{1, 2} (MonadImpl I) where
  Hom A B := ImplHom A B
  id A :=
    { map              := fun _ a => a
      isMonadMorphism  := IsMonadMorphism.id (instM := A.instMonad)
      perform_comm     := fun _ => rfl }
  comp {A B C} f g :=
    { map             := fun R a => g.map R (f.map R a)
      isMonadMorphism := IsMonadMorphism.comp (instM := A.instMonad) (instN := B.instMonad)
          (instP := C.instMonad) f.isMonadMorphism g.isMonadMorphism
      perform_comm    := fun c =>
          Eq.trans (congrArg (g.map _) (f.perform_comm c)) (g.perform_comm c) }
  id_comp _ := ImplHom.ext (fun _ => rfl)
  comp_id _ := ImplHom.ext (fun _ => rfl)
  assoc _ _ _ := ImplHom.ext (fun _ => rfl)

end Silmaril.Machine.MemInterface.V2.MonadImpl
