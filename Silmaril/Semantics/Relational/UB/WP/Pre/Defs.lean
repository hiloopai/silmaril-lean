module

public import Silmaril.Semantics.Relational.UB.Bind.Defs

/-!
# Input preimage weakest preconditions

Given a continuation `f : α → Catastrophic β`, the **input preimage WP** lifts postconditions
on a computed result `Catastrophic β` back to preconditions on the input computation
`Catastrophic α` via `bind`. Where the existing `wp Q x` works directly on the output
computation, `Pre f Q x := Q (bind x f)` transforms the postcondition through the
Kleisli action of `f`.

## Named postconditions

| Name | Meaning | Closure |
|---|---|---|
| `notUB u f` | `bind x f ≠ u` for distinguished `u` | down when `u = ⊤`, up when `u = ⊥` |
| `notTop f` | `bind x f ≠ ⊤` (= `notUB ⊤`) | down-closed |
| `notBottom f` | `bind x f ≠ ⊥` | up-closed |
| `leTarget f t` | `bind x f ≤ t` | down-closed |
| `geTarget f t` | `t ≤ bind x f` | up-closed |

The predicate `Pre f Q` itself requires no order on `Catastrophic`; all order-theoretic
closure and greatest/least precondition results appear in `Thms`.
-/

@[expose] public section

namespace Silmaril.Relational.UB.Catastrophic

variable {α β : Type*}

/-- The **input preimage WP**: `x` satisfies postcondition `Q : Catastrophic β → Prop` via
continuation `f : α → Catastrophic β` iff the composed computation `bind x f` satisfies `Q`.
No order on `Catastrophic` is required; this is the ordinary preimage of `Q` under `bind · f`. -/
def Pre (f : α → Catastrophic β) (Q : Catastrophic β → Prop) (x : Catastrophic α) : Prop :=
  Q (bind x f)

/-- Safety with respect to a **distinguished UB element** `u : Catastrophic β`. The element
`u` need not be `⊤`; for `Catastrophic` the standard UB is `⊤` (see `notTop`). The name
`notUB` deliberately leaves `u` free: some carriers distinguish several UB levels or use a
dedicated bottom/divergence element, neither of which is `⊤`. -/
def notUB (u : Catastrophic β) (f : α → Catastrophic β) (x : Catastrophic α) : Prop :=
  Pre f (· ≠ u) x

/-- Top-safety: `bind x f ≠ ⊤`. Equal to `notUB ⊤ f`.
On `Catastrophic α`, the top element is the unique catastrophic UB tag, so this is equivalent
to `wp (fun _ => True) (bind x f)`. -/
abbrev notTop (f : α → Catastrophic β) : Catastrophic α → Prop := notUB ⊤ f

/-- Non-emptiness: `bind x f ≠ ⊥` (the empty defined set). Equal to `notUB ⊥ f`. -/
abbrev notBottom (f : α → Catastrophic β) : Catastrophic α → Prop := notUB ⊥ f

/-- The **≤-postcondition**: the composed result is at most `t` in the refinement order.
Down-closed in `x` under monotonic bind (see `Thms.leTarget_of_le`). -/
def leTarget (f : α → Catastrophic β) (t : Catastrophic β) (x : Catastrophic α) : Prop :=
  Pre f (· ≤ t) x

/-- The **≥-postcondition**: the composed result is at least `t` in the refinement order.
Up-closed in `x` under monotonic bind (see `Thms.geTarget_of_le`). -/
def geTarget (f : α → Catastrophic β) (t : Catastrophic β) (x : Catastrophic α) : Prop :=
  Pre f (t ≤ ·) x

/-- The **candidate least precondition** for `geTarget f t`:
the greatest lower bound of all inputs that satisfy the lower-bound postcondition.
This is a *candidate* because it need not itself satisfy `geTarget f t` without
further hypotheses on `f` (see `Thms.geTarget_candidate_not_satisfies`). -/
noncomputable def geTargetCandidate (f : α → Catastrophic β) (t : Catastrophic β) : Catastrophic α :=
  sInf {x | t ≤ bind x f}

end Silmaril.Relational.UB.Catastrophic
