module

public import Silmaril.Semantics.Evaluator.UB.Defs
public import Silmaril.Semantics.Evaluator.Thms

/-!
Proofs for `Silmaril.Semantics.Evaluator.UB.Thms`: transport commutes
with mapTy.
-/

public section
namespace Silmaril.Proofs.Semantics.Evaluator.UB.Flatten

open Silmaril.Semantics.Evaluator

universe u v

variable {m : Type u → Type v} {n : Type u → Type v}
variable {Stmt : Type u} {Ctx : Type u} {Ty : Type u} {Ty' : Type u}

/-- Transport commutes with mapTy: a monad morphism preserves `Functor.map`
because `f <$> x = x >>= pure ∘ f`, and the morphism preserves bind and pure.
Requires both source and target monads to be lawful. -/
theorem transport_mapTy_run [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (φ : MonadMorphism m n) [hφ : IsMonadMorphism m n φ]
    (f : Ty → Ty') (eval : Eval m Stmt Ctx Ty)
    (stmt : Stmt) (ctx : Ctx) :
    φ (f <$> eval.run stmt ctx) = f <$> φ (eval.run stmt ctx) := by
  -- Step 1: f <$> x = x >>= fun a => pure (f a)   [LawfulMonad m]
  -- Step 2: φ (x >>= k) = φ x >>= (φ ∘ k)         [IsMonadMorphism]
  -- Step 3: φ (pure a) = pure a                     [IsMonadMorphism]
  -- Step 4: x >>= fun a => pure (f a) = f <$> x    [LawfulMonad n]
  rw [map_eq_pure_bind f (eval.run stmt ctx), hφ.map_bind]
  simp only [hφ.map_pure, bind_pure_comp]

end Silmaril.Proofs.Semantics.Evaluator.UB.Flatten
