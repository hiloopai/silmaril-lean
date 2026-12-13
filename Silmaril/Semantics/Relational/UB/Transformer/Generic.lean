module

public import Silmaril.Semantics.Relational.UB.Transformer.Defs
-- `_root_.ReaderT.run_bind`, `_root_.StateT.run_bind`, `_root_.ExceptT.run_bind`
-- and `ExceptT.ext` are `@[simp]` lemmas from Mathlib.Control.Monad.Basic.
import Mathlib.Control.Monad.Basic

/-!
# Generic preservation of ordered-monad structure by `ReaderT`, `StateT`, `ExceptT`

Preservation results parametric over any `[Monad m]` with **explicit**
hypotheses about extremal elements and monotonicity.  These do not use
the concrete `Catastrophic` carrier; specialising the hypotheses to
`Catastrophic.{bind_top, bind_bot, bind_mono}` recovers the results in
`Transformer/Thms.lean`.

## What is generic vs model-only

**Generic (this file)**: bind left-absorption at ⊤/⊥, bind monotonicity, for
any `[Monad m]` with appropriate order.

**Model-only** (`Transformer/Thms.lean`): atomicity of `Catastrophic.pure`,
the WP predicate transformer, the exact Except error/UB distinction.

## Proof technique

For the bind theorems, `change` unfolds the transformer `>>=` to the base
monad `>>=` via the definitional equality for each transformer, then applies
the supplied base-monad hypothesis.  For `ExceptT`, the existing simp lemmas
`_root_.ExceptT.run_bind` and `ExceptT.run_mk` are used after `ExceptT.ext`.

## Universe convention

`m : Type u → Type u` is required (same input/output universe).  `ReaderT ρ m`,
`StateT σ m`, and `ExceptT ε m` all preserve this universe when `ρ σ ε : Type u`.
-/

@[expose] public section

namespace Silmaril.Generic

universe u

variable {m : Type u → Type u} [Monad m]
variable {α β ρ σ ε : Type u}

/-! ### Generic: `ReaderT ρ m` -/

section ReaderT

/-- An absorbing base value propagates through bind independently of any order. -/
theorem readerT_bind_ub_left
    (bad : m α) (v : m β)
    (hbind_ub : ∀ (k : α → m β), bad >>= k = v)
    (k : α → ReaderT ρ m β) :
    ((fun _ => bad) : ReaderT ρ m α) >>= k = fun _ => v := by
  funext r
  change bad >>= (fun a => k a r) = v
  exact hbind_ub (fun a => k a r)

/-- **Left top-absorption for `ReaderT ρ m`**: if the base `bind` left-absorbs `⊤`,
so does `ReaderT ρ m` (pointwise in `r`).

**Hypothesis** `hbind_top`: `∀ k, (⊤ : m α) >>= k = ⊤`.

Specialisation to `Catastrophic`: `Reader.bind_top_left` in `Transformer/Thms.lean`
(uses `Catastrophic.bind_top` as `hbind_top`). -/
theorem readerT_bind_top_left
    [Top (m α)] [Top (m β)]
    (hbind_top : ∀ (k : α → m β), (⊤ : m α) >>= k = ⊤)
    (k : α → ReaderT ρ m β) :
    ((fun _ => (⊤ : m α)) : ReaderT ρ m α) >>= k = fun _ => ⊤ :=
  readerT_bind_ub_left _ _ hbind_top k

/-- **Left bot-absorption for `ReaderT ρ m`**: if the base `bind` left-absorbs `⊥`,
so does `ReaderT ρ m`.

Specialisation: `Reader.bind_bot_left` in `Transformer/Thms.lean`. -/
theorem readerT_bind_bot_left
    [Bot (m α)] [Bot (m β)]
    (hbind_bot : ∀ (k : α → m β), (⊥ : m α) >>= k = ⊥)
    (k : α → ReaderT ρ m β) :
    ((fun _ => (⊥ : m α)) : ReaderT ρ m α) >>= k = fun _ => ⊥ :=
  readerT_bind_ub_left _ _ hbind_bot k

/-- **Bind jointly monotone for `ReaderT ρ m`**: if the base `bind` is jointly
monotone, so is `ReaderT ρ m` bind (pointwise in `r`).

**Hypothesis** `hbind_mono`: base `bind` is jointly monotone in both arguments.

Specialisation: `Reader.bind_mono` in `Transformer/Thms.lean`. -/
theorem readerT_bind_mono
    [Preorder (m α)] [Preorder (m β)]
    (hbind_mono : ∀ {a b : m α} {k l : α → m β},
        a ≤ b → (∀ a, k a ≤ l a) → a >>= k ≤ b >>= l)
    {x y : ReaderT ρ m α} {k l : α → ReaderT ρ m β}
    (hxy : ∀ r, x r ≤ y r) (hkl : ∀ a r, k a r ≤ l a r) :
    ∀ r, (x >>= k) r ≤ (y >>= l) r := by
  intro r
  change x r >>= (fun a => k a r) ≤ y r >>= (fun a => l a r)
  exact hbind_mono (hxy r) (fun a => hkl a r)

end ReaderT

/-! ### Generic: `StateT σ m`

For `StateT`, the top/bot elements live in `m (α × σ)`, not `m α`; the
continuation ranges over `(result, state)` pairs.  Results about result-only
elements of `m α` do not lift to `StateT σ m α` without pairing with the state. -/

section StateT

/-- An absorbing base value propagates through bind independently of any order. -/
theorem stateT_bind_ub_left
    (bad : m (α × σ)) (v : m (β × σ))
    (hbind_ub : ∀ (k : α × σ → m (β × σ)), bad >>= k = v)
    (k : α → StateT σ m β) :
    ((fun _ => bad) : StateT σ m α) >>= k = fun _ => v := by
  funext s
  change bad >>= (fun (a, s') => k a s') = v
  exact hbind_ub (fun (a, s') => k a s')

/-- **Left top-absorption for `StateT σ m`**: if the base `bind` on `m (α × σ)`
left-absorbs `⊤`, so does `StateT σ m` (pointwise in `s`).

**Key point**: `hbind_top` talks about `⊤ : m (α × σ)` with continuations
`α × σ → m (β × σ)` — it must quantify over both result and state.

Specialisation: `State.bind_top_left` in `Transformer/Thms.lean`. -/
theorem stateT_bind_top_left
    [Top (m (α × σ))] [Top (m (β × σ))]
    (hbind_top : ∀ (k : α × σ → m (β × σ)), (⊤ : m (α × σ)) >>= k = ⊤)
    (k : α → StateT σ m β) :
    ((fun _ => (⊤ : m (α × σ))) : StateT σ m α) >>= k = fun _ => ⊤ :=
  stateT_bind_ub_left _ _ hbind_top k

/-- **Left bot-absorption for `StateT σ m`**.

Specialisation: `State.bind_bot_left` in `Transformer/Thms.lean`. -/
theorem stateT_bind_bot_left
    [Bot (m (α × σ))] [Bot (m (β × σ))]
    (hbind_bot : ∀ (k : α × σ → m (β × σ)), (⊥ : m (α × σ)) >>= k = ⊥)
    (k : α → StateT σ m β) :
    ((fun _ => (⊥ : m (α × σ))) : StateT σ m α) >>= k = fun _ => ⊥ :=
  stateT_bind_ub_left _ _ hbind_bot k

/-- **Bind jointly monotone for `StateT σ m`**: requires monotonicity of the
continuation over all `(result, state)` pairs `(a, s')`; base-result-only
monotonicity is **insufficient** for the state type.

Specialisation: `State.bind_mono` in `Transformer/Thms.lean`. -/
theorem stateT_bind_mono
    [Preorder (m (α × σ))] [Preorder (m (β × σ))]
    (hbind_mono : ∀ {a b : m (α × σ)} {k l : α × σ → m (β × σ)},
        a ≤ b → (∀ p, k p ≤ l p) → a >>= k ≤ b >>= l)
    {x y : StateT σ m α} {k l : α → StateT σ m β}
    (hxy : ∀ s, x s ≤ y s) (hkl : ∀ a s', k a s' ≤ l a s') :
    ∀ s, (x >>= k) s ≤ (y >>= l) s := by
  intro s
  change x s >>= (fun (a, s') => k a s') ≤ y s >>= (fun (a, s') => l a s')
  exact hbind_mono (hxy s) (fun (a, s') => hkl a s')

end StateT

/-! ### Generic: `ExceptT ε m`

The order on `ExceptT ε m α` is the order on `m (Except ε α)` via the `run`
projection.  Error branches (`Except.error`) in the bind are fixed and cannot
be changed by the continuation `k`; the monotonicity hypothesis for `k` only
needs to cover the `.ok` case, but the natural formulation over all
`Except ε α` values subsumes this. -/

section ExceptT

/-- An absorbing base value propagates through bind independently of any order. -/
theorem exceptT_bind_ub_left
    (bad : m (Except ε α)) (v : m (Except ε β))
    (hbind_ub : ∀ (k : Except ε α → m (Except ε β)),
        bad >>= k = v)
    (k : α → ExceptT ε m β) :
    (ExceptT.mk bad : ExceptT ε m α) >>= k = ExceptT.mk v := by
  apply ExceptT.ext
  simp only [_root_.ExceptT.run_bind, ExceptT.run_mk]
  exact hbind_ub _

/-- **Left top-absorption for `ExceptT ε m`**: if the base `bind` on
`m (Except ε α)` left-absorbs `⊤`, so does `ExceptT ε m`.

Specialisation: `Except.bind_top_left` in `Transformer/Thms.lean`. -/
theorem exceptT_bind_top_left
    [Top (m (Except ε α))] [Top (m (Except ε β))]
    (hbind_top : ∀ (k : Except ε α → m (Except ε β)),
        (⊤ : m (Except ε α)) >>= k = ⊤)
    (k : α → ExceptT ε m β) :
    (ExceptT.mk (⊤ : m (Except ε α)) : ExceptT ε m α) >>= k = ExceptT.mk ⊤ :=
  exceptT_bind_ub_left _ _ hbind_top k

/-- **Left bot-absorption for `ExceptT ε m`**.

Specialisation: `Except.bind_bot_left` in `Transformer/Thms.lean`. -/
theorem exceptT_bind_bot_left
    [Bot (m (Except ε α))] [Bot (m (Except ε β))]
    (hbind_bot : ∀ (k : Except ε α → m (Except ε β)),
        (⊥ : m (Except ε α)) >>= k = ⊥)
    (k : α → ExceptT ε m β) :
    (ExceptT.mk (⊥ : m (Except ε α)) : ExceptT ε m α) >>= k = ExceptT.mk ⊥ :=
  exceptT_bind_ub_left _ _ hbind_bot k

/-- **Bind monotone for `ExceptT ε m`**: the order is via `run`.  Error branches
are unaffected by `k`; the `le_refl _` on `.error` reflects that the error value
is preserved by the bind and needs no monotonicity from `k`.

Specialisation: `Except.bind_mono` in `Transformer/Thms.lean`. -/
theorem exceptT_bind_mono
    [Preorder (m (Except ε α))] [Preorder (m (Except ε β))]
    (hbind_mono : ∀ {a b : m (Except ε α)} {k l : Except ε α → m (Except ε β)},
        a ≤ b → (∀ e, k e ≤ l e) → a >>= k ≤ b >>= l)
    {x y : ExceptT ε m α} {k l : α → ExceptT ε m β}
    (hxy : x.run ≤ y.run) (hkl : ∀ a, (k a).run ≤ (l a).run) :
    (x >>= k).run ≤ (y >>= l).run := by
  simp only [_root_.ExceptT.run_bind]
  exact hbind_mono hxy (fun e => match e with
    | .ok a    => hkl a
    | .error _ => le_refl _)

end ExceptT

end Silmaril.Generic
