module

public import Silmaril.Semantics.Evaluator.Thms

/-!
# Concrete evaluator instantiations and checked morphisms

## Instantiations

* **`Except (ε ⊕ ρ)`**: The simplest monad with both typed errors and typed UB.
  Errors are `.inl e`, UB is `.inr r`. The two are definitionally disjoint.

* **`StateT σ (Except (ε ⊕ ρ))`**: A stateful evaluator that can raise errors
  or signal UB. The state is threaded; errors and UB discard it.

## Checked morphisms

* **`liftExcept`**: `Except (ε ⊕ ρ) ~> StateT σ (Except (ε ⊕ ρ))` lifts
  a pure-error computation into a stateful one, threading the state unchanged.
  It is an `IsMonadMorphism` and transports errors and UB.

## Observation

The key observation function: given an evaluator in `Except (ε ⊕ ρ)`, running
it yields `Except.ok result`, `Except.error (.inl e)` for a typed error, or
`Except.error (.inr r)` for typed UB. The position and kind of errors/UB are
explicit in the `ε ⊕ ρ` sum.

## Deterministic vs nondeterministic UB models

The instantiations here are **deterministic**: `Except (ε ⊕ ρ)` produces exactly
one outcome per evaluation. This contrasts with the **nondeterministic** set-level
UB models in `Silmaril.Semantics.Relational.UB`:

* `Explicit Result Reason` is a *set* of `(Result, Option Reason)` pairs —
  nondeterministic, every branch is explicitly tracked.
* `Catastrophic Result` is a *set* of `Result` values plus a UB flag —
  nondeterministic, UB collapses the entire outcome space.

A bridge between these models requires more than matching type names. The
obligations are:

1. **Observation agreement:** Given a deterministic evaluator in `Except (ε ⊕ ρ)`,
   its singleton outcome must be a member of the corresponding `Explicit` or
   `Catastrophic` set for the same input. This is a *soundness* statement:
   the deterministic run is consistent with the nondeterministic specification.

2. **Naturality at run:** The bridge must commute with `Eval.run` pointwise —
   not just at the type level, but as equalities on concrete evaluations. For
   a bridge `β : Except (ε ⊕ ρ) α → Explicit α ρ`, the square
   `β ∘ eval.run s c = spec.run s c` must hold for each `(s, c)`.

3. **Effects preservation:** The bridge must state which effects are preserved.
   `Except` is total (always terminates, always produces exactly one outcome).
   `Explicit.bind` threads UB reasons through; `Catastrophic.bind` absorbs them.
   A bridge from `Except (ε ⊕ ρ)` to `Explicit` preserves the UB reason
   (the `.inr r` maps to `.some r`). A bridge to `Catastrophic` loses it
   (UB is a boolean flag, not typed).

4. **Disjointness:** `Except (ε ⊕ ρ)` has definitional disjointness between
   errors and UB (the `CanErrorOrUB.disjoint` proof). The set-level models
   may represent this differently — `Explicit` pairs track errors and UB
   independently, `Catastrophic` collapses UB into the flag. The bridge must
   relate these representations explicitly.

## Alignment with `Evaluator.Category` (#9794)

The evaluator-category module defines its own observation types in the
`Silmaril.Semantics.Evaluator.Category` namespace:

* `Category.PureOutcome E Q R` ≅ `PureOutcome ε ρ Ty` — structurally
  identical (`.ok`/`.error`/`.ub` with the same field types).
* `Category.EvalOutcome S E Q R` ≅ `StatefulOutcome σ ε ρ Ty` — same
  three constructors, field order differs (state before result in
  `EvalOutcome.ok`, after in `StatefulOutcome.ok`).

A canonical bridge (field-reordering isomorphisms) between these observation
types should live in a file that imports both modules. The bridge must be
proved bijective (not just type-matching) so that observation agreement
transfers across the two presentations.
-/

@[expose] public section

namespace Silmaril.Semantics.Evaluator

universe u

variable {ε : Type u} {ρ : Type u} {σ : Type u}
variable {Stmt : Type u} {Ctx : Type u} {Ty : Type u}

-- ============================================================
-- § 1. Except (ε ⊕ ρ) evaluator
-- ============================================================

/-- A pure evaluator in `Except (ε ⊕ ρ)`: errors and UB are explicit in
the return type. -/
abbrev PureEval (ε : Type u) (ρ : Type u) (Stmt : Type u) (Ctx : Type u) (Ty : Type u) :=
  Eval (Except (ε ⊕ ρ)) Stmt Ctx Ty

/-- Observe the outcome of a pure evaluator. The three-way case analysis
makes errors, UB and success explicit. -/
inductive PureOutcome (ε : Type u) (ρ : Type u) (Ty : Type u) where
  | ok (value : Ty)
  | error (e : ε)
  | ub (reason : ρ)

/-- Convert an `Except (ε ⊕ ρ) Ty` to a `PureOutcome`. -/
def PureOutcome.ofExcept : Except (ε ⊕ ρ) Ty → PureOutcome ε ρ Ty
  | .ok v => .ok v
  | .error (.inl e) => .error e
  | .error (.inr r) => .ub r

/-- Run a pure evaluator and classify the outcome. -/
def PureEval.observe (eval : PureEval ε ρ Stmt Ctx Ty) (stmt : Stmt) (ctx : Ctx) :
    PureOutcome ε ρ Ty :=
  PureOutcome.ofExcept (eval.run stmt ctx)

-- ============================================================
-- § 2. StateT σ (Except (ε ⊕ ρ)) evaluator
-- ============================================================

/-- A stateful evaluator with typed errors and UB. -/
abbrev StatefulEval (σ : Type u) (ε : Type u) (ρ : Type u)
    (Stmt : Type u) (Ty : Type u) :=
  Eval (StateT σ (Except (ε ⊕ ρ))) Stmt σ Ty

/-- The outcome of a stateful evaluator, including the final state on success. -/
inductive StatefulOutcome (σ : Type u) (ε : Type u) (ρ : Type u) (Ty : Type u) where
  | ok (value : Ty) (finalState : σ)
  | error (e : ε)
  | ub (reason : ρ)

/-- Convert a `StateT σ (Except (ε ⊕ ρ))` result to a `StatefulOutcome`. -/
def StatefulOutcome.ofExcept : Except (ε ⊕ ρ) (Ty × σ) → StatefulOutcome σ ε ρ Ty
  | .ok (v, s) => .ok v s
  | .error (.inl e) => .error e
  | .error (.inr r) => .ub r

/-- Run a stateful evaluator and classify the outcome. -/
def StatefulEval.observe (eval : StatefulEval σ ε ρ Stmt Ty) (stmt : Stmt) (init : σ) :
    StatefulOutcome σ ε ρ Ty :=
  StatefulOutcome.ofExcept ((eval.run stmt init).run init)

-- ============================================================
-- § 3. Lifting: Except to StateT
-- ============================================================

/-- Lift a pure-error computation into a stateful one, threading the state
unchanged. -/
def liftExcept : MonadMorphism (Except (ε ⊕ ρ)) (StateT σ (Except (ε ⊕ ρ))) :=
  fun x => StateT.mk fun s => (·, s) <$> x

instance instIsMonadMorphismLiftExcept :
    IsMonadMorphism (Except (ε ⊕ ρ)) (StateT σ (Except (ε ⊕ ρ))) liftExcept where
  map_pure a := by
    funext s
    show (Prod.mk · s) <$> (Except.ok a) = Except.ok (a, s)
    rfl
  map_bind x k := by
    funext s
    -- LHS: liftExcept (x >>= k) s = (Prod.mk · s) <$> (x >>= k)
    -- RHS: (liftExcept x >>= fun a => liftExcept (k a)) s
    show (Prod.mk · s) <$> (x >>= k) =
      ((fun a => StateT.mk fun s' => (Prod.mk · s') <$> k a) =<<
        StateT.mk fun s' => (Prod.mk · s') <$> x) s
    simp only [StateT.mk, Bind.bind, Except.bind]
    cases x with
    | error e => rfl
    | ok a => rfl

instance instTransportsErrorLiftExcept :
    TransportsError (Except (ε ⊕ ρ)) (StateT σ (Except (ε ⊕ ρ))) ε liftExcept where
  map_raiseErr _ := by
    funext _
    rfl

instance instTransportsUBLiftExcept :
    TransportsUB (Except (ε ⊕ ρ)) (StateT σ (Except (ε ⊕ ρ))) ρ liftExcept where
  map_signalUB _ := by
    funext _
    rfl

-- ============================================================
-- § 4. Pure ↔ Stateful bridge
-- ============================================================

/-- A pure evaluator lifted to a stateful one (state is threaded unchanged). -/
def PureEval.toStateful (eval : PureEval ε ρ Stmt Ctx Ty) :
    Eval (StateT Ctx (Except (ε ⊕ ρ))) Stmt Ctx Ty :=
  eval.transport liftExcept

-- ============================================================
-- § 5. Consistency checks
-- ============================================================

/-- Error observation is consistent: `PureOutcome.ofExcept` on a raised error
produces `PureOutcome.error`. -/
theorem PureOutcome.ofExcept_raiseErr (e : ε) :
    PureOutcome.ofExcept (CanError.raiseErr (α := Ty) (m := Except (ε ⊕ ρ)) e) = .error e := rfl

/-- UB observation is consistent: `PureOutcome.ofExcept` on a signalled UB
produces `PureOutcome.ub`. -/
theorem PureOutcome.ofExcept_signalUB (r : ρ) :
    PureOutcome.ofExcept (CanUB.signalUB (α := Ty) (m := Except (ε ⊕ ρ)) r) = .ub r := rfl

/-- Success observation is consistent. -/
theorem PureOutcome.ofExcept_pure (v : Ty) :
    PureOutcome.ofExcept (pure v : Except (ε ⊕ ρ) Ty) = .ok v := rfl

/-- Stateful error observation is consistent. -/
theorem StatefulOutcome.ofExcept_raiseErr (e : ε) :
    StatefulOutcome.ofExcept
      (CanError.raiseErr (α := Ty × σ) (m := Except (ε ⊕ ρ)) e) = .error e := rfl

/-- Stateful UB observation is consistent. -/
theorem StatefulOutcome.ofExcept_signalUB (r : ρ) :
    StatefulOutcome.ofExcept
      (CanUB.signalUB (α := Ty × σ) (m := Except (ε ⊕ ρ)) r) = .ub r := rfl

/-- Stateful success observation is consistent. -/
theorem StatefulOutcome.ofExcept_pure (v : Ty) (s : σ) :
    StatefulOutcome.ofExcept (Except.ok (v, s) : Except (ε ⊕ ρ) (Ty × σ)) = .ok v s := rfl

end Silmaril.Semantics.Evaluator
