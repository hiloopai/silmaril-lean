module

public import Silmaril.Semantics.Relational.UB.Transformer.Defs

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

## Definitional equality

Each `Reader`/`State`/`Except` operation is **definitionally equal** to
the corresponding stdlib transformer operation at `Catastrophic.monadCore`.
The proofs use `funext` + `rfl` or `simp` with the existing `run_bind`
simp lemmas (`_root_.ReaderT.run_bind` etc.) already used in `ElgotMonads`.

## Model-only scope

All results in this file are **model-only**: they tie the concrete
`Catastrophic` carrier to the stdlib transformers.  Generic ordered-monad
preservation is in `Transformer/Generic.lean`.
-/

@[expose] public section

namespace Silmaril.Relational.UB

variable {α β ρ σ ε : Type*}

/-! ### Named `Bind` and `Monad` values for `Catastrophic`

These are **not** global `instance`s. -/

/-- The `Bind` structure backed by `Catastrophic.bind`. NOT a global instance. -/
def Catastrophic.coreBind : Bind Catastrophic := ⟨@Catastrophic.bind⟩

/-- A `Monad` structure for `Catastrophic` backed by `Catastrophic.{pure,bind}`.
Lean derives `map`, `seq` etc. from the defaults `map f x := bind x (pure ∘ f)`.
NOT a global instance. -/
noncomputable def Catastrophic.monadCore : Monad Catastrophic where
  pure  := Catastrophic.pure
  bind  := Catastrophic.bind

/-! ### Reader shape ↔ `ReaderT ρ Catastrophic`

`ReaderT ρ Catastrophic α` is definitionally `ρ → Catastrophic α`, the same
carrier as our Reader shape.  The `bind` for `ReaderT ρ m` requires only
`[Bind m]`.

Proofs use `_root_.ReaderT.run_bind`, the existing simp lemma
`(x >>= f).run r = x.run r >>= fun a => (f a).run r` (see `ElgotMonads`). -/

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
instances.  Task 4c0b73bb may supply the global instance via its typeclass layer. -/

/-- The `MonadLift` from `Catastrophic` to `ReaderT ρ Catastrophic`
induced by `Reader.lift`. NOT a global instance. -/
def Reader.liftInst : MonadLift Catastrophic (ReaderT ρ Catastrophic) where
  monadLift := Reader.lift

/-- `Reader.liftInst.monadLift` equals the standard `ReaderT.instMonadLift`. -/
theorem Reader.liftInst_eq (x : Catastrophic α) (r : ρ) :
    (Reader.liftInst (ρ := ρ)).monadLift x r =
      @ReaderT.instMonadLift ρ Catastrophic |>.monadLift x r := rfl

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
def State.liftInst : MonadLift Catastrophic (StateT σ Catastrophic) where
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

/-- `Except.throwError e` is `Catastrophic.pure (.error e)`: a **defined**
result, not catastrophic UB.  This equals `ExceptT.mk (pure (.error e))` at
`Catastrophic.monadCore`. -/
theorem Except.throwError_def (e : ε) :
    (Except.throwError e : Catastrophic (_root_.Except ε α)) =
      (ExceptT.mk (Catastrophic.pure (.error e)) : ExceptT ε Catastrophic α) := rfl

/-- `Except.lift x` is `Catastrophic.map .ok x`, which equals `(.ok) <$> x`
under `Catastrophic.monadCore`. -/
theorem Except.lift_def (x : Catastrophic α) :
    Except.lift (ε := ε) x = Catastrophic.map .ok x := rfl

/-- The `MonadLift` from `Catastrophic` to `ExceptT ε Catastrophic`
induced by `Except.lift`. NOT a global instance. -/
def Except.liftInst : MonadLift Catastrophic (ExceptT ε Catastrophic) where
  monadLift := Except.lift

end Silmaril.Relational.UB
