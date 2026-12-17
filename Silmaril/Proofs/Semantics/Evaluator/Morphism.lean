module

public import Silmaril.Semantics.Evaluator.Defs

/-!
Proofs for `Silmaril.Semantics.Evaluator.Thms`: pipeline fusion through
morphisms.
-/

public section
namespace Silmaril.Proofs.Semantics.Evaluator.Morphism

open Silmaril.Semantics.Evaluator

universe u v

variable {m : Type u → Type v} {n : Type u → Type v}
variable {Stmt₁ : Type u} {Stmt₂ : Type u} {Ctx : Type u}
variable {Ty₁ : Type u} {Ty₂ : Type u}

-- ============================================================
-- Pipeline fusion (pointwise)
-- ============================================================

/-- Transport of a pipeline at a specific statement and context equals
the pipeline of the transported components. -/
theorem transport_pipeline_run [Monad m] [Monad n]
    (φ : MonadMorphism m n) [hφ : IsMonadMorphism m n φ]
    (first : Eval m Stmt₁ Ctx Ty₁) (second : Eval m Stmt₂ Ctx Ty₂)
    (compose : Ty₁ → Stmt₂) (stmt : Stmt₁) (ctx : Ctx) :
    φ (first.run stmt ctx >>= fun result => second.run (compose result) ctx) =
      φ (first.run stmt ctx) >>= fun result => φ (second.run (compose result) ctx) :=
  hφ.map_bind (first.run stmt ctx) (fun result => second.run (compose result) ctx)

end Silmaril.Proofs.Semantics.Evaluator.Morphism
