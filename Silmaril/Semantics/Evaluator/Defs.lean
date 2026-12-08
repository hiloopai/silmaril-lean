module

public import Silmaril.Prelude.UB.Defs

/-!
# Abstract monadic evaluator model

An evaluator transforms statements into observed results in an effect monad `m`.
The monad is parameterized, and typed error/UB capabilities are expressed as
separate type-class constraints rather than being baked into a fixed monad stack.

## Design

* **Generic scope:** `Stmt`, `Ctx`, `Ty` (the value/observation type) are
  parameters, not fixed types. Each concrete language instantiates them.
* **Capability classes:** `CanError m ε` (typed recoverable errors) and
  `CanUB m ρ` (typed UB with position/reason) express what a monad can do,
  without fixing the monad. An evaluator that needs both constrains both.
* **Monad morphism:** `IsMonadMorphism` is a bind-preserving natural
  transformation between evaluation monads. It carries `pure`-preservation
  and `bind`-preservation, plus typed error/UB transport laws via
  `TransportsError` and `TransportsUB`.
* **Pipeline transport:** Given a morphism `φ : m ~> n`, an evaluator in `m`
  transports to `n` by post-composing with `φ`. Fusion of two morphisms
  composes the evaluators.

## Relationship to existing types

* `Silmaril.UB α` (`Prelude/UB`) is used for the UB tag in concrete
  instantiations.
* `Silmaril.Relational.UB.Explicit` and `Catastrophic` provide
  **nondeterministic** set-level UB models. The instantiations here
  (`Except (ε ⊕ ρ)`) are **deterministic** — single-outcome. A bridge
  between the two must prove observation agreement and naturality at
  `Eval.run`, not just type-level similarity. See `Examples.lean` for the
  precise obligations.
* The session skeleton (`Machine.SQLite.Session`) already parameterizes
  components by a monad `m`; this provides the general theory.

## Relationship to `Cslib.IsMonadHom`

`Cslib.IsMonadHom m n f` is the existing monad-hom structure for
`f : ∀ {α}, m α → n α`. It extends `IsApplicativeHom`/`IsFunctorHom`,
so carries `map_map`, `map_seq`, etc. alongside `map_pure`/`map_bind`.
`IsMonadMorphism` is equivalent but serves a different role:

* **Class vs structure.** `IsMonadMorphism` is a `class`, enabling
  automatic instance resolution for identity, composition, and transport.
  `Cslib.IsMonadHom` is a `structure` passed explicitly.
* **Minimal axioms.** `IsMonadMorphism` requires only `map_pure` and
  `map_bind`. The extra `IsApplicativeHom`/`IsFunctorHom` fields are
  derivable when both monads are lawful (which they always are for our
  evaluator instantiations).
* **Error/UB transport.** `IsMonadMorphism` is extended by
  `TransportsError`, `TransportsUB`, and `IsEvalMorphism` — the
  evaluator-specific transport laws not present in Cslib.
* **Equivalence.** `Thms.lean` provides `toIsMonadHom` and
  `ofIsMonadHom` certificates converting between the two
  (given `LawfulMonad` for the forward direction).
-/

@[expose] public section

namespace Silmaril.Semantics.Evaluator

universe u v

-- ============================================================
-- § 1. Capability classes
-- ============================================================

/-- A monad that can raise typed recoverable errors. The error value is
recoverable: a handler can inspect it and resume. This is weaker than
`MonadExcept` (which also requires `tryCatch`); we require only raising. -/
class CanError (m : Type u → Type v) (ε : Type u) where
  /-- Raise a recoverable error. -/
  raiseErr : {α : Type u} → ε → m α

/-- A monad that can signal typed undefined behaviour. The UB carries a
reason (position, kind) and is **not** recoverable: once UB is signalled,
the computation's result is unspecified. No `catch` is provided. -/
class CanUB (m : Type u → Type v) (ρ : Type u) where
  /-- Signal undefined behaviour with the given reason. -/
  signalUB : {α : Type u} → ρ → m α

/-- A monad that supports both error and UB, with a witness that the two
are distinguishable: an error is never UB and vice versa. This is the
"only-one" variant: at each step, at most one of error or UB occurs. -/
class CanErrorOrUB (m : Type u → Type v) (ε : Type u) (ρ : Type u)
    extends CanError m ε, CanUB m ρ where
  /-- Errors and UB are distinguishable in the monad. -/
  disjoint : {α : Type u} → (e : ε) → (r : ρ) →
    (raiseErr (α := α) e : m α) ≠ (signalUB (α := α) r : m α)

-- ============================================================
-- § 2. Capability laws
-- ============================================================

/-- Error is a left zero for bind: `raiseErr e >>= k = raiseErr e`. -/
class LawfulError (m : Type u → Type v) (ε : Type u) [Monad m] [CanError m ε] : Prop where
  raiseErr_bind : {α : Type u} → {β : Type u} → (e : ε) → (k : α → m β) →
    CanError.raiseErr e >>= k = (CanError.raiseErr (α := β) e : m β)

/-- UB is a left zero for bind: `signalUB r >>= k = signalUB r`. -/
class LawfulUB (m : Type u → Type v) (ρ : Type u) [Monad m] [CanUB m ρ] : Prop where
  signalUB_bind : {α : Type u} → {β : Type u} → (r : ρ) → (k : α → m β) →
    CanUB.signalUB r >>= k = (CanUB.signalUB (α := β) r : m β)

-- ============================================================
-- § 3. Generic evaluator
-- ============================================================

/-- A monadic evaluator: given a statement and a read context (the "state"
visible to the evaluator), produce a result in `m`. The state parameter
is the *observation type* of the environment, not necessarily the full
mutable state. -/
structure Eval (m : Type u → Type v) (Stmt : Type u) (Ctx : Type u) (Ty : Type u) where
  /-- Run one statement in the given context, producing a typed result. -/
  run : Stmt → Ctx → m Ty

/-- A stateful evaluator: the monad `m` carries mutable state `σ`, and
the evaluator is an `Eval (StateT σ m)` with the state available as
context. -/
abbrev Eval.Stateful (m : Type u → Type v) [Monad m]
    (Stmt : Type u) (σ : Type u) (Ty : Type u) :=
  Eval (StateT σ m) Stmt σ Ty

-- ============================================================
-- § 4. Monad morphism
-- ============================================================

/-- A natural transformation between type constructors at a fixed universe. -/
def MonadMorphism (m : Type u → Type v) (n : Type u → Type v) :=
  {α : Type u} → m α → n α

/-- A monad morphism preserves `pure` and `bind`. This is the evaluator-level
analogue of `Cslib.IsMonadHom`, stated for a polymorphic family rather
than a single-type map.

**Identity:** `MonadMorphism.id` is an `IsMonadMorphism`.
**Composition:** the composition of two `IsMonadMorphism`s is one. -/
class IsMonadMorphism (m : Type u → Type v) (n : Type u → Type v)
    [Monad m] [Monad n] (φ : MonadMorphism m n) : Prop where
  map_pure : {α : Type u} → (a : α) → φ (pure a : m α) = (pure a : n α)
  map_bind : {α : Type u} → {β : Type u} → (x : m α) → (k : α → m β) →
    φ (x >>= k) = φ x >>= (fun a => φ (k a))

namespace MonadMorphism

variable {m : Type u → Type v} {n : Type u → Type v} {p : Type u → Type v}

/-- The identity morphism. -/
def id : MonadMorphism m m := fun x => x

/-- Composition of morphisms. -/
def comp (ψ : MonadMorphism n p) (φ : MonadMorphism m n) : MonadMorphism m p :=
  fun x => ψ (φ x)

end MonadMorphism

-- ============================================================
-- § 5. Error and UB transport through morphisms
-- ============================================================

/-- A monad morphism that preserves error signalling. -/
class TransportsError (m : Type u → Type v) (n : Type u → Type v)
    (ε : Type u) [CanError m ε] [CanError n ε] (φ : MonadMorphism m n) : Prop where
  map_raiseErr : {α : Type u} → (e : ε) →
    φ (CanError.raiseErr (α := α) e : m α) = (CanError.raiseErr (α := α) e : n α)

/-- A monad morphism that preserves UB signalling. -/
class TransportsUB (m : Type u → Type v) (n : Type u → Type v)
    (ρ : Type u) [CanUB m ρ] [CanUB n ρ] (φ : MonadMorphism m n) : Prop where
  map_signalUB : {α : Type u} → (r : ρ) →
    φ (CanUB.signalUB (α := α) r : m α) = (CanUB.signalUB (α := α) r : n α)

/-- A full evaluator morphism: a monad morphism that preserves both
error and UB signalling. -/
class IsEvalMorphism (m : Type u → Type v) (n : Type u → Type v)
    (ε : Type u) (ρ : Type u)
    [Monad m] [Monad n] [CanError m ε] [CanError n ε]
    [CanUB m ρ] [CanUB n ρ] (φ : MonadMorphism m n) : Prop where
  toIsMonadMorphism : IsMonadMorphism m n φ
  toTransportsError : TransportsError m n ε φ
  toTransportsUB : TransportsUB m n ρ φ

-- ============================================================
-- § 6. Evaluator transport
-- ============================================================

variable {Stmt : Type u} {Ctx : Type u} {Ty : Type u}

/-- Transport an evaluator along a monad morphism. -/
def Eval.transport {m : Type u → Type v} {n : Type u → Type v}
    (φ : MonadMorphism m n) (eval : Eval m Stmt Ctx Ty) : Eval n Stmt Ctx Ty where
  run stmt ctx := φ (eval.run stmt ctx)

-- ============================================================
-- § 7. Concrete capability instances
-- ============================================================

section Instances

variable {ε : Type u} {ρ : Type u} {σ : Type u}

/-- `Except ε` can raise errors of type `ε`. -/
instance : CanError (Except ε) ε where
  raiseErr e := Except.error e

/-- `ExceptT ε m` can raise errors of type `ε`. -/
instance {m : Type u → Type v} [Monad m] : CanError (ExceptT ε m) ε where
  raiseErr e := ExceptT.mk (pure (.error e))

/-- `Except (ε ⊕ ρ)` can raise errors (via `.inl`). -/
instance instCanErrorExceptSum : CanError (Except (ε ⊕ ρ)) ε where
  raiseErr e := Except.error (.inl e)

/-- `Except (ε ⊕ ρ)` can signal UB (via `.inr`). -/
instance instCanUBExceptSum : CanUB (Except (ε ⊕ ρ)) ρ where
  signalUB r := Except.error (.inr r)

/-- `Except (ε ⊕ ρ)` has disjoint error and UB. -/
instance : CanErrorOrUB (Except (ε ⊕ ρ)) ε ρ where
  disjoint _ _ h := by
    change Except.error (Sum.inl _) = Except.error (Sum.inr _) at h
    cases h

/-- `StateT σ m` inherits error capability from `m`. -/
instance {m : Type u → Type v} [Monad m] [CanError m ε] :
    CanError (StateT σ m) ε where
  raiseErr e := StateT.mk fun _ => CanError.raiseErr e

/-- `StateT σ m` inherits UB capability from `m`. -/
instance {m : Type u → Type v} [Monad m] [CanUB m ρ] :
    CanUB (StateT σ m) ρ where
  signalUB r := StateT.mk fun _ => CanUB.signalUB r

end Instances

end Silmaril.Semantics.Evaluator
