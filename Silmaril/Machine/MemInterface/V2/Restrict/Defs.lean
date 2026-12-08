module

public import Silmaril.Machine.MemInterface.V2.StepCat.Defs
public import Silmaril.Machine.MemInterface.V2.MonadImpl.Defs

/-!
# Restriction functors along interface arrows

An interface arrow `φ : I ⟶ J` translates `J`-commands forward and
`J`-replies backward into `I`-replies.  This induces **restriction** functors
that pull models of `J` back to models of `I`:

- `StepCat.restrict φ : StepCat J ⥤ StepCat I` (concrete step models)
- `MonadImpl.restrict φ A : MonadImpl I` (monadic implementations, object-level)
- `MonadImpl.restrictFunctor φ : MonadImplCat J ⥤ MonadImplCat I` (full functor)
- `MonadInterface.restrict φ` (typeclass restriction, for direct use)

Both functors are **contravariant** in `φ`: a wider interface (more commands)
restricts to a narrower one.

## Identity and composition coherence

- `restrict (𝟙 I)` is naturally isomorphic to the identity functor.
- `restrict (φ ≫ ψ)` is naturally isomorphic to `restrict ψ ⋙ restrict φ`.

(Definitional equalities; proved in `Thms`.)
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2

open CategoryTheory MemInterface

/-! ## Step-model restriction -/

namespace StepCat

/-- Restrict a step model along an interface arrow `φ : I ⟶ J`.

The state type is unchanged.  The step function sends command `c : I.Cmd` to
`φ.cmdMap c : J.Cmd`, runs the `J`-step, and translates the `J`-reply back
to an `I`-reply via `φ.replyMap`. -/
def restrict {I J : Interface} (φ : I ⟶ J) (M : StepModel J) : StepModel I where
  State := M.State
  step  := fun s c =>
    let (r, s') := M.step s (φ.cmdMap c)
    (φ.replyMap c r, s')

/-- A morphism `f : M ⟶ N` in `StepCat J` induces a morphism
`restrict φ M ⟶ restrict φ N` in `StepCat I` with the same underlying state
map. -/
def restrictHom {I J : Interface} (φ : I ⟶ J)
    {M N : StepModel J} (f : M ⟶ N) :
    restrict φ M ⟶ restrict φ N where
  fn   := f.fn
  comm := fun s c => by
    show (match N.step (f.fn s) (φ.cmdMap c) with | (r, s') => (φ.replyMap c r, s')) =
      Prod.map id f.fn (match M.step s (φ.cmdMap c) with | (r, s') => (φ.replyMap c r, s'))
    rw [f.comm s (φ.cmdMap c)]
    cases M.step s (φ.cmdMap c)
    rfl

/-- The restriction functor `StepCat J ⥤ StepCat I` induced by `φ : I ⟶ J`. -/
def restrictFunctor {I J : Interface} (φ : I ⟶ J) : StepModel J ⥤ StepModel I where
  obj    M   := restrict φ M
  map    f   := restrictHom φ f
  map_id _   := StepHom.ext rfl
  map_comp _ _ := StepHom.ext rfl

end StepCat

/-! ## Monadic implementation restriction -/

namespace MonadImpl

/-- Restrict a bundled monadic implementation along an interface arrow.

The monad is unchanged.  The perform operation sends `I`-command `c` to
`φ.cmdMap c : J.Cmd`, runs the `J`-perform, and translates the reply back
via `φ.replyMap` using `bind` and `pure`. -/
def restrict {I J : Interface} (φ : I ⟶ J) (A : MonadImpl J) : MonadImpl I where
  Monad      := A.Monad
  instMonad  := A.instMonad
  instLawful := A.instLawful
  perform    := fun c =>
    let _ := A.instMonad
    A.perform (φ.cmdMap c) >>= (fun r => pure (φ.replyMap c r))

/-- An implementation morphism `f : A ⟶ B` in `MonadImplCat J` induces a
morphism `restrict φ A ⟶ restrict φ B` in `MonadImplCat I`. -/
def restrictHom {I J : Interface} (φ : I ⟶ J)
    {A B : MonadImpl J} (f : ImplHom A B) :
    ImplHom (restrict φ A) (restrict φ B) where
  map             := f.map
  isMonadMorphism := f.isMonadMorphism
  perform_comm    := fun c => by
    let _ := A.instMonad
    let _ := B.instMonad
    show f.map _ (A.perform (φ.cmdMap c) >>= fun r => pure (φ.replyMap c r)) =
      (B.perform (φ.cmdMap c) >>= fun r => pure (φ.replyMap c r))
    rw [f.isMonadMorphism.bind_comm, f.perform_comm]
    congr 1
    funext r
    exact f.isMonadMorphism.pure_comm _

/-- The restriction functor `MonadImplCat J ⥤ MonadImplCat I` induced by
`φ : I ⟶ J`. -/
def restrictFunctor {I J : Interface} (φ : I ⟶ J) :
    MonadImpl J ⥤ MonadImpl I where
  obj    A   := restrict φ A
  map    f   := restrictHom φ f
  map_id _   := ImplHom.ext (fun _ => rfl)
  map_comp _ _ := ImplHom.ext (fun _ => rfl)

end MonadImpl

/-! ## Typeclass restriction -/

namespace MonadInterface

open MonadImpl

/-- Restrict a `MonadInterface J M` to a `MonadInterface I M` along `φ : I ⟶ J`.

For direct use without bundling. -/
@[instance_reducible] def restrict {I J : Interface} {M : Type → Type} [_root_.Monad M]
    (φ : I ⟶ J) [MonadInterface J M] :
    MonadInterface I M where
  perform c :=
    MonadInterface.perform (I := J) (φ.cmdMap c) >>= (fun r => pure (φ.replyMap c r))

end MonadInterface

end Silmaril.Machine.MemInterface.V2
