module

public import Silmaril.Machine.MemInterface.V2.Free.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

/-!
# Initiality of the free request tree

The free request tree `FreeI I` is the **initial** `I`-implementation: for any
`[LawfulMonad M]` and `[MonadInterface I M]`, `FreeI.interp` is the **unique**
monad morphism from `FreeI I` to `M` preserving the `perform` handler.

We state initiality in two equivalent forms:
1. `interp_unique` (structural form): uniqueness in terms of `pure` and `request`.
2. `freeInterpHom_unique` (categorical form): uniqueness as an `ImplHom`.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Free

open CategoryTheory MemInterface MonadImpl

variable {I : Interface}

/-! ## Uniqueness of interpretation -/

/-- **Initiality** (structural): any family `η` that maps `ret a` to `pure a`
and `request c k` to `perform c >>= η ∘ k` must equal `FreeI.interp`. -/
theorem interp_unique {M : Type → Type} [Monad M] [LawfulMonad M] [MonadInterface I M]
    (η : ∀ {A}, FreeI I A → M A)
    (h_ret  : ∀ {A} (a : A), η (.ret a) = pure a)
    (h_req  : ∀ {A} (c : I.Cmd) (k : I.Reply c → FreeI I A),
                η (.request c k) = MonadInterface.perform c >>= fun r => η (k r)) :
    ∀ {A} (m : FreeI I A), η m = FreeI.interp m := by
  intro A m
  induction m with
  | ret a       => rw [h_ret, FreeI.interp_ret]
  | request c k ih =>
      rw [h_req, FreeI.interp_request]
      congr 1; funext r; exact ih r

/-- **Initiality** (monad-morphism form): any monad morphism `η` preserving
`perform` must equal `FreeI.interp`. -/
theorem interp_unique_monad {M : Type → Type} [Monad M] [LawfulMonad M] [MonadInterface I M]
    (η : ∀ A, FreeI I A → M A)
    (h_pure    : ∀ {A} (a : A), η A (pure a) = pure a)
    (h_bind    : ∀ {A B} (m : FreeI I A) (f : A → FreeI I B),
                   η B (m >>= f) = η A m >>= fun a => η B (f a))
    (h_perform : ∀ (c : I.Cmd), η _ (MonadInterface.perform c) = MonadInterface.perform c) :
    ∀ {A} (m : FreeI I A), η A m = FreeI.interp m := by
  apply interp_unique (η := fun m => η _ m)
  · intro A a; exact h_pure a
  · intro A c k
    -- .request c k = (perform c >>= k) in FreeI I
    have hpf : MonadInterface.perform (I := I) (M := FreeI I) c = .request c .ret :=
      FreeI.perform_def c
    -- η (.request c k) = η (perform_FreeI c >>= k)
    --   = η (perform_FreeI c) >>= fun r => η (k r)   [by h_bind]
    --   = perform_M c >>= fun r => η (k r)             [by h_perform]
    have hbind : η A (.request c k) = η _ (MonadInterface.perform (I := I) (M := FreeI I) c) >>= fun r => η A (k r) := by
      have : (.request c k : FreeI I A) = MonadInterface.perform (I := I) (M := FreeI I) c >>= k := by
        rw [hpf]; simp [FreeI.bind_request, FreeI.bind_ret]
      rw [this, h_bind (MonadInterface.perform c) k]
    rw [hbind, h_perform c]

/-! ## The bundled free implementation -/

/-- The canonical bundled free implementation. -/
def freeMonadImpl (I : Interface) : MonadImpl I where
  Monad      := FreeI I
  instMonad  := FreeI.instMonad
  instLawful := FreeI.instLawfulMonad
  perform    := MonadInterface.perform (M := FreeI I)

/-! ## The unique interpretation morphism -/

/-- The unique `ImplHom` from `freeMonadImpl I` to any implementation `A`. -/
def freeInterpHom (A : MonadImpl I) : ImplHom (freeMonadImpl I) A where
  map         := fun _ m =>
    letI := A.instMonad; letI := A.instLawful
    letI : MonadInterface I A.Monad := ⟨A.perform⟩
    FreeI.interp m
  isMonadMorphism :=
    letI : _root_.Monad (freeMonadImpl I).Monad := (freeMonadImpl I).instMonad
    letI : _root_.Monad A.Monad := A.instMonad
    letI : @LawfulMonad A.Monad A.instMonad := A.instLawful
    letI : MonadInterface I A.Monad := ⟨A.perform⟩
    { pure_comm := fun a =>
        letI : _root_.Monad A.Monad := A.instMonad
        letI : @LawfulMonad A.Monad A.instMonad := A.instLawful
        letI : MonadInterface I A.Monad := ⟨A.perform⟩
        FreeI.interp_ret a
      bind_comm := fun m f => FreeI.interp_bind m f }
  perform_comm := fun c =>
    letI : _root_.Monad A.Monad := A.instMonad
    letI : @LawfulMonad A.Monad A.instMonad := A.instLawful
    letI : MonadInterface I A.Monad := ⟨A.perform⟩
    by simp only [freeMonadImpl]; simp [FreeI.interp, FreeI.perform_def]

/-- The interpretation morphism is unique. -/
theorem freeInterpHom_unique {A : MonadImpl I} (f : ImplHom (freeMonadImpl I) A) :
    f = freeInterpHom A := by
  apply ImplHom.ext; intro R; funext m
  simp only [freeMonadImpl] at m
  simp only [freeInterpHom]
  exact
    letI : _root_.Monad A.Monad := A.instMonad
    letI : @LawfulMonad A.Monad A.instMonad := A.instLawful
    letI : MonadInterface I A.Monad := ⟨A.perform⟩
    @interp_unique_monad I A.Monad A.instMonad A.instLawful ⟨A.perform⟩
      (η := fun R m => f.map R m)
      (h_pure := fun a =>
          @IsMonadMorphism.pure_comm (freeMonadImpl I).Monad A.Monad
            (freeMonadImpl I).instMonad A.instMonad f.map f.isMonadMorphism _ a)
      (h_bind := fun m g =>
          @IsMonadMorphism.bind_comm (freeMonadImpl I).Monad A.Monad
            (freeMonadImpl I).instMonad A.instMonad f.map f.isMonadMorphism _ _ m g)
      (h_perform := fun c => by
          have := f.perform_comm c
          simp only [freeMonadImpl] at this
          exact this)
      m

/-! ## Categorical initiality -/

/-- There is a unique `ImplHom` from the free implementation to any implementation.
This witnesses `freeMonadImpl I` as the initial object in `MonadImplCat I`. -/
instance freeInterpHom_instUnique {I : Interface} (A : MonadImpl I) :
    Unique (ImplHom (freeMonadImpl I) A) where
  default := freeInterpHom A
  uniq f  := freeInterpHom_unique f

/-- `freeMonadImpl I` is the **initial object** in the category of lawful monadic
`I`-implementations. -/
def freeMonadImpl_isInitial {I : Interface} :
    CategoryTheory.Limits.IsInitial (freeMonadImpl I : MonadImpl I) :=
  CategoryTheory.Limits.IsInitial.ofUnique _

end Silmaril.Machine.MemInterface.V2.Free
