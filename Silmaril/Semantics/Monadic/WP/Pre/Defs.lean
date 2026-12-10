module

public import Mathlib.Order.Basic

/-!
# Generic input-preimage weakest precondition

Given a continuation `f : α → m β`, the **input preimage WP** lifts postconditions on the
computed result `m β` back to preconditions on the input computation `m α` via `bind`:

  `Pre f Q x := Q (x >>= f)`

This requires only `[Bind m]`; no monad laws, no order, and no specific structure on `m`.
The only law that holds without further hypotheses is the weakest-implication unfolding
(`pre_satisfies`). Pure-input reduction and composition require `[LawfulMonad m]`.

## Five named postconditions

| Definition | Postcondition | Required extras |
|---|---|---|
| `notUB ub f` | `x >>= f ≠ ub` for a chosen element `ub : m β` | none beyond `Bind` |
| `notTop f` | `x >>= f ≠ ⊤` | `[Top (m β)]` |
| `notBottom f` | `x >>= f ≠ ⊥` | `[Bot (m β)]` |
| `leTarget f t` | `x >>= f ≤ t` | `[LE (m β)]` |
| `geTarget f t` | `t ≤ x >>= f` | `[LE (m β)]` |

Order-theoretic closure and lattice precondition results appear in `Thms`.

## Relationship to Catastrophic

`Silmaril.Relational.UB.Catastrophic.Pre` is a parallel specialisation using the named
`Catastrophic.bind` function (which is not a `Bind` instance by design). All the same
structural laws hold there; see the `Catastrophic` theorems for the concrete API.
-/

universe u

@[expose] public section

namespace Silmaril.Semantics.Monadic.WP

variable {m : Type u → Type u} [Bind m] {α β : Type u}

/-- The **generic input preimage WP**: `x` satisfies postcondition `Q : m β → Prop` via
continuation `f : α → m β` iff the composed computation `x >>= f` satisfies `Q`.
No order on `m` is required; this is the ordinary preimage of `Q` under `(· >>= f)`. -/
def Pre (f : α → m β) (Q : m β → Prop) (x : m α) : Prop :=
  Q (x >>= f)

/-- Safety with respect to a **distinguished UB element** `ub : m β`.
The element `ub` is passed explicitly and is not assumed to equal `⊤` or `⊥`. -/
def notUB (ub : m β) (f : α → m β) (x : m α) : Prop :=
  Pre f (· ≠ ub) x

/-- Top-safety: `x >>= f ≠ ⊤`. Equal to `notUB ⊤ f`. -/
abbrev notTop [Top (m β)] (f : α → m β) : m α → Prop := notUB ⊤ f

/-- Non-emptiness: `x >>= f ≠ ⊥`. Equal to `notUB ⊥ f`. -/
abbrev notBottom [Bot (m β)] (f : α → m β) : m α → Prop := notUB ⊥ f

/-- The **≤-postcondition**: the composed result is at most `t` in the ambient order.
Down-closed in `x` under any monotone `(· >>= f)` (see `Thms.leTarget_of_le`). -/
def leTarget [LE (m β)] (f : α → m β) (t : m β) (x : m α) : Prop :=
  Pre f (· ≤ t) x

/-- The **≥-postcondition**: the composed result is at least `t` in the ambient order.
Up-closed in `x` under any monotone `(· >>= f)` (see `Thms.geTarget_of_le`). -/
def geTarget [LE (m β)] (f : α → m β) (t : m β) (x : m α) : Prop :=
  Pre f (t ≤ ·) x

end Silmaril.Semantics.Monadic.WP
