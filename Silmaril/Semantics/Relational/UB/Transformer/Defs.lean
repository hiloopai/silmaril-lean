module

public import Silmaril.Semantics.Relational.UB.Bind.Defs

/-!
# Transformer shapes over Catastrophic UB — definitions

Three monad-transformer shapes applied to `Catastrophic α = WithTop (Set α)`.
Each is presented as a carrier with its unit (`pure`), composition (`bind`),
and base lift (`lift`).

| Shape | Kleisli arrow `α → T β` | Bind | Unit `a : α` | Lift `x : Catastrophic α` |
|---|---|---|---|---|
| `Reader ρ` | `ρ → Catastrophic β` | pointwise | `fun _ => pure a` | `fun _ => x` |
| `State σ`  | `σ → Catastrophic (β × σ)` | state-threaded | `fun s => pure (a, s)` | `fun s => map (·, s) x` |
| `Except ε` | `Catastrophic (Except ε β)` | error-or-UB routing | `pure (.ok a)` | `map .ok x` |

## Structural notes

The order on `Reader` and `State` shapes is pointwise (`Pi.instLE`).  Theorems
about these shapes are in `Transformer/Thms.lean`.

The critical **Except** distinction: a native `raiseError e` is a *defined*
result `Catastrophic.pure (.error e)`, strictly below ⊤.  The lifted base UB
`lift ⊤ = ⊤` is catastrophic.  See `Thms.lean` for the formal separation.
-/

@[expose] public section

namespace Silmaril.Relational.UB

variable {α β γ ρ σ ε : Type*}

/-! ### Reader transformer -/

namespace Reader

/-- The unit of the Reader shape: inject `a` as a constant environment-independent computation. -/
def pure (a : α) : ρ → Catastrophic α := fun _ => Catastrophic.pure a

/-- The bind of the Reader shape: thread the environment `r` to both stages. -/
noncomputable def bind (x : ρ → Catastrophic α) (k : α → ρ → Catastrophic β) : ρ → Catastrophic β :=
  fun r => Catastrophic.bind (x r) (fun a => k a r)

/-- Lift a base Catastrophic computation to a constant reader. -/
def lift (x : Catastrophic α) : ρ → Catastrophic α := fun _ => x

end Reader

/-! ### State transformer -/

namespace State

/-- The unit of the State shape: `a` is returned with the input state unchanged. -/
def pure (a : α) : σ → Catastrophic (α × σ) := fun s => Catastrophic.pure (a, s)

/-- The bind of the State shape: the intermediate state `s'` is threaded from
the first stage into the continuation.  The postcondition must quantify over
both the result *and* the returned state; see `Thms.lean`. -/
noncomputable def bind (x : σ → Catastrophic (α × σ)) (k : α → σ → Catastrophic (β × σ)) :
    σ → Catastrophic (β × σ) :=
  fun s => Catastrophic.bind (x s) (fun (a, s') => k a s')

/-- Lift a base Catastrophic computation into the State shape.  The current
state is threaded as the returned state.  `map (·, s)` propagates UB exactly:
`lift ⊤ s = ⊤`. -/
noncomputable def lift (x : Catastrophic α) : σ → Catastrophic (α × σ) :=
  fun s => Catastrophic.map (fun a => (a, s)) x

end State

/-! ### Exception transformer -/

namespace Except

/-- The unit of the Except shape: inject `a` as a successful `.ok` result. -/
def pure (a : α) : Catastrophic (_root_.Except ε α) := Catastrophic.pure (.ok a)

/-- The bind of the Except shape: `.ok` results route to the continuation;
`.error` results are re-wrapped as defined (non-UB) outcomes.  Catastrophic UB
in the first stage propagates as `⊤`. -/
noncomputable def bind (x : Catastrophic (_root_.Except ε α))
    (k : α → Catastrophic (_root_.Except ε β)) : Catastrophic (_root_.Except ε β) :=
  Catastrophic.bind x fun e => match e with
    | .ok a    => k a
    | .error e => Catastrophic.pure (.error e)

/-- Lift a base Catastrophic computation into the Except shape.  The lifted
computation can only produce `.ok` results; it cannot produce a native error.
`lift ⊤ = ⊤` (UB propagates). -/
noncomputable def lift (x : Catastrophic α) : Catastrophic (_root_.Except ε α) :=
  Catastrophic.map .ok x

/-- A *native* error: a **defined** (non-UB) outcome.  Distinct from lifted UB:
`raiseError e ≠ ⊤`.

Note: `throwError` is a Lean 4 reserved identifier; we use `raiseError` here. -/
def raiseError (e : ε) : Catastrophic (_root_.Except ε α) := Catastrophic.pure (.error e)

end Except

end Silmaril.Relational.UB
