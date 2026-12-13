module

public import Silmaril.Semantics.Relational.UB.Transformer.Thms
import Mathlib.Control.Monad.Basic

/-!
# Connecting transformer shapes to the standard library transformers

Establishes the relationship between our named Catastrophic transformer
operations and the standard Lean/Mathlib `ReaderT`, `StateT`, `ExceptT`
constructors instantiated to `Catastrophic`.

## Why not a global `Monad Catastrophic` instance?

`Bind/Defs.lean` explains the design decision: `Catastrophic = WithTop (Set α)`.
Adding a global `Monad Catastrophic` instance would overlap with `WithTop`'s
existing instances; they would synthesise
`bind : Catastrophic α → (Set α → Catastrophic β) → Catastrophic β` (treating
the top-level `Option`/`WithTop` as the monad layer) rather than the intended
`α → Catastrophic β` continuation type.

We therefore provide:
- `Catastrophic.coreBind : Bind Catastrophic` backed by `Catastrophic.bind`.
  Sufficient for `ReaderT ρ Catastrophic` (which needs only `[Bind m]`).
- `Catastrophic.monadCore : Monad Catastrophic` backed by
  `Catastrophic.{pure,bind}`.  Used for `StateT σ Catastrophic` and
  `ExceptT ε Catastrophic`, which need a full `Monad`.

**Neither is a global `instance`.**

The `run_*` equations below specialize Lean's standard transformer operations
with the named monad. They allow the model's WP laws to be used on standard
transformer computations.
-/

@[expose] public section

namespace Silmaril.Relational.UB

variable {α β ρ σ ε : Type*}

/-! ### Named `Bind` and `Monad` values for `Catastrophic`

These are **not** global `instance`s. -/

/-- The `Bind` structure backed by `Catastrophic.bind`. NOT a global instance. -/
@[reducible] noncomputable def Catastrophic.coreBind : Bind Catastrophic := ⟨@Catastrophic.bind⟩

/-- A `Monad` structure for `Catastrophic` backed by `Catastrophic.{pure,bind}`.
Lean derives `map`, `seq` etc. from the defaults `map f x := bind x (pure ∘ f)`.
NOT a global instance. -/
@[reducible] noncomputable def Catastrophic.monadCore : Monad Catastrophic where
  pure  := Catastrophic.pure
  bind  := Catastrophic.bind

/-! ### Reader shape ↔ `ReaderT ρ Catastrophic`

`ReaderT ρ Catastrophic α` is definitionally `ρ → Catastrophic α`, the same
carrier as our Reader shape.  The `bind` for `ReaderT ρ m` requires only
`[Bind m]`.

-/

/-- `Reader.pure a` is pointwise `Catastrophic.pure a`, which is exactly the
definition of `pure` for `ReaderT ρ Catastrophic`. -/
theorem Reader.pure_def (a : α) (r : ρ) : Reader.pure a r = Catastrophic.pure a := rfl

/-- `Reader.bind x k` agrees with the standard `ReaderT.bind x k` at
`Catastrophic.coreBind`: both reduce to
`fun r => Catastrophic.bind (x r) (fun a => k a r)`. -/
theorem Reader.bind_def (x : ρ → Catastrophic α) (k : α → ρ → Catastrophic β) (r : ρ) :
    Reader.bind x k r = Catastrophic.bind (x r) (fun a => k a r) := rfl

/-- `Reader.lift x` is `fun _ => x`, which equals the standard `ReaderT.instMonadLift`
applied to `x`. -/
theorem Reader.lift_def (x : Catastrophic α) (r : ρ) : Reader.lift x r = x := rfl

/-! ### Reader `MonadLift` values

These witness the standard `MonadLift` interface without registering global
instances. -/

/-- The `MonadLift` from `Catastrophic` to `ReaderT ρ Catastrophic`
induced by `Reader.lift`. NOT a global instance. -/
@[reducible] def Reader.liftInst : MonadLift Catastrophic (ReaderT ρ Catastrophic) where
  monadLift := Reader.lift

/-! ### State shape ↔ `StateT σ Catastrophic`

`StateT σ Catastrophic α` is definitionally `σ → Catastrophic (α × σ)`, the
same carrier as our State shape. -/

/-- `State.pure a` is `fun s => Catastrophic.pure (a, s)`, which is exactly the
definition of `pure` for `StateT σ Catastrophic`. -/
theorem State.pure_def (a : α) (s : σ) : State.pure a s = Catastrophic.pure (a, s) := rfl

/-- `State.bind x k` agrees with the standard `StateT.bind x k` at
`Catastrophic.monadCore`: both reduce to
`fun s => Catastrophic.bind (x s) (fun (a, s') => k a s')`. -/
theorem State.bind_def (x : σ → Catastrophic (α × σ)) (k : α → σ → Catastrophic (β × σ))
    (s : σ) :
    State.bind x k s = Catastrophic.bind (x s) (fun (a, s') => k a s') := rfl

/-- `State.lift x s` is `Catastrophic.map (fun a => (a, s)) x`, which equals
`(fun a => (a, s)) <$> x` under `Catastrophic.monadCore`. -/
theorem State.lift_def (x : Catastrophic α) (s : σ) :
    State.lift x s = Catastrophic.map (fun a => (a, s)) x := rfl

/-- The `MonadLift` from `Catastrophic` to `StateT σ Catastrophic`
induced by `State.lift`. NOT a global instance. -/
@[reducible] noncomputable def State.liftInst : MonadLift Catastrophic (StateT σ Catastrophic) where
  monadLift := State.lift

/-! ### Except shape ↔ `ExceptT ε Catastrophic`

`ExceptT ε Catastrophic α` is definitionally `Catastrophic (Except ε α)`, the
same carrier as our Except shape. -/

/-- `Except.pure a` is `Catastrophic.pure (.ok a)`, which is exactly the
definition of `pure` for `ExceptT ε Catastrophic`. -/
theorem Except.pure_def (a : α) :
    Except.pure (ε := ε) a = Catastrophic.pure (.ok a) := rfl

/-- `Except.bind x k` agrees with the standard `ExceptT.bind x k` at
`Catastrophic.monadCore`: both reduce to
`Catastrophic.bind x (fun | .ok a => k a | .error e => Catastrophic.pure (.error e))`. -/
theorem Except.bind_def (x : Catastrophic (_root_.Except ε α))
    (k : α → Catastrophic (_root_.Except ε β)) :
    Except.bind x k =
      Catastrophic.bind x fun e => match e with
        | .ok a    => k a
        | .error e => Catastrophic.pure (.error e) := rfl

/-- `Except.raiseError e` is `Catastrophic.pure (.error e)`: a **defined**
result, not catastrophic UB. -/
theorem Except.raiseError_def (e : ε) :
    (Except.raiseError e : Catastrophic (_root_.Except ε α)) =
      Catastrophic.pure (.error e) := rfl

/-- `Except.lift x` is `Catastrophic.map .ok x`, which equals `(.ok) <$> x`
under `Catastrophic.monadCore`. -/
theorem Except.lift_def (x : Catastrophic α) :
    Except.lift (ε := ε) x = Catastrophic.map .ok x := rfl

/-- The `MonadLift` from `Catastrophic` to `ExceptT ε Catastrophic`
induced by `Except.lift`. NOT a global instance. -/
@[reducible] noncomputable def Except.liftInst : MonadLift Catastrophic (ExceptT ε Catastrophic) where
  monadLift := Except.lift

/-! ### Standard transformer operations

Only the base monad is supplied locally. Lean synthesizes the standard transformer
and lift instances, so these statements check the operations used by clients. -/

section

attribute [local instance] Catastrophic.monadCore

universe u
variable {A B R S E : Type u}

theorem Reader.run_pure (a : A) (r : R) :
    (Pure.pure a : ReaderT R Catastrophic A).run r = Reader.pure a r := rfl

theorem Reader.run_bind (x : ReaderT R Catastrophic A) (k : A → ReaderT R Catastrophic B)
    (r : R) : (x >>= k).run r = Reader.bind x k r := rfl

theorem Reader.run_lift (x : Catastrophic A) (r : R) :
    (monadLift x : ReaderT R Catastrophic A).run r = Reader.lift x r := rfl

theorem State.run_pure (a : A) (s : S) :
    (Pure.pure a : StateT S Catastrophic A).run s = State.pure a s := rfl

theorem State.run_bind (x : StateT S Catastrophic A) (k : A → StateT S Catastrophic B)
    (s : S) : (x >>= k).run s = State.bind x k s := rfl

theorem State.run_lift (x : Catastrophic A) (s : S) :
    (monadLift x : StateT S Catastrophic A).run s = State.lift x s := rfl

theorem Except.run_pure (a : A) :
    (Pure.pure a : ExceptT E Catastrophic A).run = Except.pure a := rfl

theorem Except.run_bind (x : ExceptT E Catastrophic A) (k : A → ExceptT E Catastrophic B) :
    (x >>= k).run = Except.bind x.run (fun a => (k a).run) := by
  rw [ExceptT.run_bind]
  apply congrArg (Catastrophic.bind x.run)
  funext e; cases e <;> rfl

theorem Except.run_lift (x : Catastrophic A) :
    (monadLift x : ExceptT E Catastrophic A).run = Except.lift x := rfl

theorem Except.run_throw (e : E) :
    (throw e : ExceptT E Catastrophic A).run = Except.raiseError e := rfl

/-! ### Weakest preconditions on standard transformer binds -/

theorem Reader.wp_run_bind (x : ReaderT R Catastrophic A) (k : A → ReaderT R Catastrophic B)
    (Q : B → Prop) (r : R) :
    Catastrophic.wp Q ((x >>= k).run r) ↔
      Catastrophic.wp (fun a => Catastrophic.wp Q ((k a).run r)) (x.run r) := by
  rw [Reader.run_bind]
  exact Reader.wp_bind_iff x k Q r

/-- The continuation receives the state produced by the first stage. -/
theorem State.wp_run_bind (x : StateT S Catastrophic A) (k : A → StateT S Catastrophic B)
    (Q : B × S → Prop) (s : S) :
    Catastrophic.wp Q ((x >>= k).run s) ↔
      Catastrophic.wp (fun p => Catastrophic.wp Q ((k p.1).run p.2)) (x.run s) := by
  rw [State.run_bind]
  exact State.wp_bind_iff x k (fun b t => Q (b, t)) s

/-- A native error bypasses the continuation and must satisfy the postcondition. -/
theorem Except.wp_run_bind (x : ExceptT E Catastrophic A) (k : A → ExceptT E Catastrophic B)
    (Q : _root_.Except E B → Prop) :
    Catastrophic.wp Q (x >>= k).run ↔
      Catastrophic.wp (fun e => match e with
        | .ok a => Catastrophic.wp Q (k a).run
        | .error err => Q (.error err)) x.run := by
  rw [Except.run_bind]
  exact Except.wp_bind_iff _ _ _

end

end Silmaril.Relational.UB
