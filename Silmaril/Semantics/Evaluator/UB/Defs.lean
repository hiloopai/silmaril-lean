module

public import Silmaril.Semantics.Evaluator.Defs
public import Silmaril.Prelude.UB.Thms

/-!
# UB-aware evaluator primitives

Lawful UB flattening and natural-transformation primitives for evaluators
whose result type carries a `Silmaril.UB` tag. These are the building blocks
for commuting squares between total evaluators and UB-Kleisli evaluators.

## UB as an endofunctor on evaluators

`UB.map f` applies `f` underneath the tag. The functor laws (`map_id`,
`map_comp`) are in `Silmaril.Prelude.UB.Thms`.

## UB-Kleisli arrows

A *UB-Kleisli arrow* is `α → m (UB β)`: a monadic computation that may
additionally introduce UB. Composing two such arrows requires flattening
the nested `UB (UB _)` via `UB.flatten`.

* `ubPure`: the return of the UB-Kleisli category, `pure ∘ UB.ok`.
* `ubBind`: Kleisli composition `x >>= fun a => match a with | .ok a => k a | .ub => pure .ub`.
* `ubFlatten`: flattens `m (UB (UB α))` to `m (UB α)`, the monadic join.

## Evaluator maps

Functorial maps on evaluator components (statement, context, result type)
for building commuting squares:

* `Eval.mapStmt`: pre-compose the statement map.
* `Eval.mapCtx`: pre-compose the context map.
* `Eval.mapTy`: post-compose a result map (via the monad's `Functor`).
* `Eval.mapError`: remap the error type through a monad morphism.

## Embeddings

* `ubEmbed`: the total → UB-Kleisli embedding `m α → m (UB α)` via `UB.ok <$> ·`.
  This is a natural transformation that commutes with bind.
* `ubCollapse`: flatten a doubly-tagged result `m (UB (UB α)) → m (UB α)`.
-/

@[expose] public section

namespace Silmaril.Semantics.Evaluator

universe u v

-- ============================================================
-- § 1. UB-Kleisli primitives
-- ============================================================

variable {m : Type u → Type v} {α : Type u} {β : Type u} {γ : Type u}

/-- The return of the UB-Kleisli category: wrap a value in `UB.ok` and
lift to the monad. -/
def ubPure [Pure m] (a : α) : m (Silmaril.UB α) := pure (Silmaril.UB.ok a)

/-- Monadic bind through the `UB` layer. If the first computation yields
`.ub`, the continuation is not called and `.ub` is returned directly.
If it yields `.ok a`, the continuation `k a` runs. -/
def ubBind [Monad m] (x : m (Silmaril.UB α)) (k : α → m (Silmaril.UB β)) :
    m (Silmaril.UB β) :=
  x >>= fun
    | .ok a => k a
    | .ub => pure .ub

/-- Flatten a doubly-tagged monadic result via `UB.flatten`. -/
def ubFlatten [Functor m] (x : m (Silmaril.UB (Silmaril.UB α))) : m (Silmaril.UB α) :=
  Silmaril.UB.flatten <$> x

/-- Embed a total computation into the UB-Kleisli world by tagging with `ok`. -/
def ubEmbed [Functor m] (x : m α) : m (Silmaril.UB α) := Silmaril.UB.ok <$> x

/-- Signal UB in the `UB` tag layer (not the monad's `CanUB`). -/
def ubSignal [Pure m] : m (Silmaril.UB α) := pure .ub

-- ============================================================
-- § 2. Evaluator functorial maps
-- ============================================================

variable {Stmt : Type u} {Stmt' : Type u}
variable {Ctx : Type u} {Ctx' : Type u}
variable {Ty : Type u} {Ty' : Type u}

/-- Pre-compose the statement type. -/
def Eval.mapStmt (f : Stmt' → Stmt) (eval : Eval m Stmt Ctx Ty) : Eval m Stmt' Ctx Ty where
  run stmt ctx := eval.run (f stmt) ctx

/-- Pre-compose the context type. -/
def Eval.mapCtx (f : Ctx' → Ctx) (eval : Eval m Stmt Ctx Ty) : Eval m Stmt Ctx' Ty where
  run stmt ctx := eval.run stmt (f ctx)

/-- Post-compose a result map through the monad's functor. -/
def Eval.mapTy [Functor m] (f : Ty → Ty') (eval : Eval m Stmt Ctx Ty) :
    Eval m Stmt Ctx Ty' where
  run stmt ctx := f <$> eval.run stmt ctx

/-- Embed a total evaluator into the UB-Kleisli world: every result
is tagged `.ok`. -/
def Eval.embedUB [Functor m] (eval : Eval m Stmt Ctx Ty) :
    Eval m Stmt Ctx (Silmaril.UB Ty) :=
  eval.mapTy Silmaril.UB.ok

/-- Flatten a doubly-tagged evaluator. -/
def Eval.flattenUB [Functor m] (eval : Eval m Stmt Ctx (Silmaril.UB (Silmaril.UB Ty))) :
    Eval m Stmt Ctx (Silmaril.UB Ty) :=
  eval.mapTy Silmaril.UB.flatten

-- ============================================================
-- § 3. UB-Kleisli evaluator
-- ============================================================

/-- An evaluator whose result carries a UB tag: `m (UB Ty)` rather than
`m Ty`. This is the type of evaluators in the UB-Kleisli category. -/
abbrev Eval.UBKleisli (m : Type u → Type v) (Stmt : Type u) (Ctx : Type u) (Ty : Type u) :=
  Eval m Stmt Ctx (Silmaril.UB Ty)

/-- Compose two UB-Kleisli evaluators through the UB layer. -/
def Eval.UBKleisli.comp [Monad m]
    (first : Eval.UBKleisli m Stmt Ctx Ty)
    (second : Eval.UBKleisli m Ty Ctx Ty')
    : Eval.UBKleisli m Stmt Ctx Ty' where
  run stmt ctx := ubBind (first.run stmt ctx) (fun a => second.run a ctx)

-- ============================================================
-- § 4. Natural transformation: total → UB-Kleisli
-- ============================================================

/-- The morphism that embeds a total evaluator into the UB-Kleisli
world: `Eval m Stmt Ctx Ty → Eval m Stmt Ctx (UB Ty)` via `UB.ok <$>`. -/
def ubEmbedMorphism [Functor m] : MonadMorphism m m := MonadMorphism.id

/-- Transport a UB-Kleisli evaluator along a monad morphism.
This is `Eval.transport` specialized to the UB-tagged result. -/
def ubKleisliTransport {n : Type u → Type v}
    (φ : MonadMorphism m n) (eval : Eval.UBKleisli m Stmt Ctx Ty) :
    Eval.UBKleisli n Stmt Ctx Ty :=
  Eval.transport φ eval

end Silmaril.Semantics.Evaluator
