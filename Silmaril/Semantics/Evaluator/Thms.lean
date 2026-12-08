module

public import Silmaril.Semantics.Evaluator.Defs
public import Cslib.Foundations.Control.Monad.IsMonadHom
import Silmaril.Proofs.Semantics.Evaluator.Morphism

/-!
# Evaluator morphism laws and transport theorems

## Identity and composition

* `MonadMorphism.id` preserves `pure` and `bind` (`id_isMonadMorphism`).
* The composition of two `IsMonadMorphism`s is one (`comp_isMonadMorphism`).
* Transport by `id` is the original evaluator (`transport_id`).
* Transport by `comp ψ φ` equals successive transport (`transport_comp`).

## Pipeline fusion

* Transporting an evaluator pipeline (sequential composition of evaluators
  sharing a monad) preserves the pipeline structure.

## Error and UB transport

* `TransportsError` and `TransportsUB` compose through morphism composition.

## Cslib.IsMonadHom compatibility

`IsMonadMorphism` and `Cslib.IsMonadHom` are equivalent given `LawfulMonad`:

* `toIsMonadHom`: `IsMonadMorphism m n φ → Cslib.IsMonadHom m n φ`
  (needs `LawfulMonad m` and `LawfulMonad n` to derive applicative/functor laws).
* `ofIsMonadHom`: `Cslib.IsMonadHom m n φ → IsMonadMorphism m n φ`
  (unconditional; extracts `map_pure` and `map_bind`).

**Why a separate class:** `IsMonadMorphism` is a **class** (instance-resolved
identity, composition, and transport) whereas `Cslib.IsMonadHom` is a
**structure** (explicitly passed). The class status enables automatic
composition of morphism proofs and the evaluator-specific extension hierarchy
(`TransportsError`, `TransportsUB`, `IsEvalMorphism`).
-/

public section
namespace Silmaril.Semantics.Evaluator

universe u v

variable {m : Type u → Type v} {n : Type u → Type v} {p : Type u → Type v}

-- ============================================================
-- § 1. Identity morphism laws
-- ============================================================

instance instIsMonadMorphismId [Monad m] : IsMonadMorphism m m MonadMorphism.id where
  map_pure _ := rfl
  map_bind _ _ := rfl

-- ============================================================
-- § 2. Composition morphism laws
-- ============================================================

instance instIsMonadMorphismComp [Monad m] [Monad n] [Monad p]
    (φ : MonadMorphism m n) (ψ : MonadMorphism n p)
    [hφ : IsMonadMorphism m n φ] [hψ : IsMonadMorphism n p ψ] :
    IsMonadMorphism m p (ψ.comp φ) where
  map_pure a := by
    show ψ (φ (pure a)) = pure a
    rw [hφ.map_pure, hψ.map_pure]
  map_bind x k := by
    show ψ (φ (x >>= k)) = ψ (φ x) >>= (fun a => ψ (φ (k a)))
    rw [hφ.map_bind, hψ.map_bind]

-- ============================================================
-- § 3. Transport laws
-- ============================================================

variable {Stmt : Type u} {Ctx : Type u} {Ty : Type u}

/-- Transporting by the identity morphism yields the original evaluator. -/
@[simp] theorem Eval.transport_id (eval : Eval m Stmt Ctx Ty) :
    eval.transport MonadMorphism.id = eval := rfl

/-- Transporting by a composition equals successive transport. -/
@[simp] theorem Eval.transport_comp (φ : MonadMorphism m n) (ψ : MonadMorphism n p)
    (eval : Eval m Stmt Ctx Ty) :
    eval.transport (ψ.comp φ) = (eval.transport φ).transport ψ := rfl

-- ============================================================
-- § 4. Error and UB transport composition
-- ============================================================

variable {ε : Type u} {ρ : Type u}

/-- Composition of error-transporting morphisms transports errors. -/
instance instTransportsErrorComp
    [CanError m ε] [CanError n ε] [CanError p ε]
    (φ : MonadMorphism m n) (ψ : MonadMorphism n p)
    [hφ : TransportsError m n ε φ] [hψ : TransportsError n p ε ψ] :
    TransportsError m p ε (ψ.comp φ) where
  map_raiseErr e := by
    show ψ (φ (CanError.raiseErr e)) = CanError.raiseErr e
    rw [hφ.map_raiseErr, hψ.map_raiseErr]

/-- Composition of UB-transporting morphisms transports UB. -/
instance instTransportsUBComp
    [CanUB m ρ] [CanUB n ρ] [CanUB p ρ]
    (φ : MonadMorphism m n) (ψ : MonadMorphism n p)
    [hφ : TransportsUB m n ρ φ] [hψ : TransportsUB n p ρ ψ] :
    TransportsUB m p ρ (ψ.comp φ) where
  map_signalUB r := by
    show ψ (φ (CanUB.signalUB r)) = CanUB.signalUB r
    rw [hφ.map_signalUB, hψ.map_signalUB]

-- ============================================================
-- § 5. Pipeline transport (pointwise)
-- ============================================================

variable {Stmt₁ : Type u} {Stmt₂ : Type u}
variable {Ty₁ : Type u} {Ty₂ : Type u}

/-- A two-stage evaluator pipeline: first evaluate, then continue with the
result. -/
def Eval.pipeline [Monad m] (first : Eval m Stmt₁ Ctx Ty₁)
    (second : Eval m Stmt₂ Ctx Ty₂) (compose : Ty₁ → Stmt₂) :
    Eval m Stmt₁ Ctx Ty₂ where
  run stmt ctx := first.run stmt ctx >>= fun result => second.run (compose result) ctx

/-- Transport distributes over pipeline composition (pointwise). -/
theorem Eval.transport_pipeline_run [Monad m] [Monad n]
    (φ : MonadMorphism m n) [IsMonadMorphism m n φ]
    (first : Eval m Stmt₁ Ctx Ty₁) (second : Eval m Stmt₂ Ctx Ty₂)
    (compose : Ty₁ → Stmt₂) (stmt : Stmt₁) (ctx : Ctx) :
    ((first.pipeline second compose).transport φ).run stmt ctx =
      ((first.transport φ).pipeline (second.transport φ) compose).run stmt ctx :=
  Silmaril.Proofs.Semantics.Evaluator.Morphism.transport_pipeline_run φ first second compose stmt ctx

-- ============================================================
-- § 6. Observation types for read-only vs stateful runs
-- ============================================================

/-- For a `StateT σ m` evaluator, run the underlying state computation on
an initial state and observe the final state alongside the result. -/
def Eval.Stateful.observe {σ : Type u} [Monad m]
    (eval : Eval.Stateful m Stmt σ Ty) (stmt : Stmt) (init : σ) : m (Ty × σ) :=
  (eval.run stmt init).run init

/-- A read-only stateful evaluator: the state component is preserved.
Formally, running the evaluator and projecting the final state gives back
the initial state. -/
def Eval.Stateful.PreservesState {σ : Type u} [Monad m]
    (eval : Eval.Stateful m Stmt σ Ty) : Prop :=
  ∀ (stmt : Stmt) (init : σ),
    (eval.run stmt init).run init =
      (fun result => (result, init)) <$> (Prod.fst <$> (eval.run stmt init).run init)

-- ============================================================
-- § 7. Lawful capability instances
-- ============================================================

/-- `Except ε` satisfies the error-is-left-zero law. -/
instance instLawfulErrorExcept (ε : Type u) : LawfulError (Except ε) ε where
  raiseErr_bind _ _ := rfl

/-- `Except (ε ⊕ ρ)` satisfies the error-is-left-zero law. -/
instance instLawfulErrorExceptSum : LawfulError (Except (ε ⊕ ρ)) ε where
  raiseErr_bind _ _ := rfl

/-- `Except (ε ⊕ ρ)` satisfies the UB-is-left-zero law. -/
instance instLawfulUBExceptSum : LawfulUB (Except (ε ⊕ ρ)) ρ where
  signalUB_bind _ _ := rfl

-- ============================================================
-- § 8. Cslib.IsMonadHom compatibility
-- ============================================================

/-- Convert an `IsMonadMorphism` to `Cslib.IsMonadHom`. Requires `LawfulMonad`
on both sides so that `Cslib.IsMonadHom.mk'` can derive the applicative and
functor preservation laws from `map_pure` and `map_bind`. -/
theorem IsMonadMorphism.toIsMonadHom [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (φ : MonadMorphism m n) [hφ : IsMonadMorphism m n φ] :
    Cslib.IsMonadHom m n φ :=
  .mk' hφ.map_pure hφ.map_bind

/-- Convert a `Cslib.IsMonadHom` to `IsMonadMorphism`. No lawfulness required:
`IsMonadMorphism` only needs `map_pure` and `map_bind`, both of which
`Cslib.IsMonadHom` carries (the former via `IsApplicativeHom`). -/
theorem IsMonadMorphism.ofIsMonadHom [Monad m] [Monad n]
    {φ : MonadMorphism m n} (h : Cslib.IsMonadHom m n φ) :
    IsMonadMorphism m n φ where
  map_pure := h.map_pure
  map_bind := h.map_bind

end Silmaril.Semantics.Evaluator
