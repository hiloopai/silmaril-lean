module

public import Silmaril.Semantics.Relational.UB.Bind.Defs

/-!
# Weakest preconditions over catastrophic UB

Two separate predicate transformers on `Catastrophic α`:

* `wp Q x`: safety-sensitive, demonic and liberal. `x` is not `⊤` (no possible UB) and every
  recorded result satisfies `Q`. The empty defined set passes vacuously.
* `mustWp Q x`: must-success. In addition the recorded result set is nonempty.

`wp` composes through `bind` exactly (`wp_bind`). `mustWp` composes through the staged
rule (`mustWp_bind_of_staged`) but not conversely: the nonemptiness of a bind's aggregate
result set is existential over the reached continuations, so it cannot show that every
reached continuation has a result (`mustWp_bind_not_staged`).

`Catastrophic` erases divergence, so a nonempty result set does not prove termination. These
transformers do not change the divergence treatment of trace semantics.

`Triple P f Q` is a Hoare triple over an input precondition: `P s` implies `wp Q (f s)`. It is
stated over Kleisli arrows `σ → Catastrophic τ`, not over the PDL-based
`Silmaril.Logic.Hoare.Triple`. The `Semantics` region may not import `Logic`. Its outcomes are
completed executions only, and they do not record UB. In particular its PDL test `.test p`
(`Valid.test`) filters: a failing test has no transition and passes partial correctness
vacuously, whereas a failing catastrophic assertion is `⊤` and fails `wp`.
`Process.ImageAccess.Program.wp` is a deterministic total WP. Neither is bridged here.
-/

@[expose] public section

namespace Silmaril.Relational.UB

namespace Catastrophic

variable {α σ τ : Type*}

/-- Demonic liberal WP: no possible UB, and every recorded result satisfies `Q`. -/
def wp (Q : α → Prop) : Catastrophic α → Prop
  | ⊤ => False
  | (s : Set α) => ∀ a ∈ s, Q a

/-- Must-success WP: no possible UB, at least one recorded result, and every recorded result
satisfies `Q`. -/
def mustWp (Q : α → Prop) : Catastrophic α → Prop
  | ⊤ => False
  | (s : Set α) => s.Nonempty ∧ ∀ a ∈ s, Q a

/-- Partial-correctness triple with UB safety: from every input satisfying `P`, `f` has no
possible UB and every result satisfies `Q`. -/
def Triple (P : σ → Prop) (f : σ → Catastrophic τ) (Q : τ → Prop) : Prop :=
  ∀ s, P s → wp Q (f s)

/-- Must-success triple: in addition every admitted input has at least one result.

This is *flat*: it constrains only the final result set of `f s`. If `f` is a bind, it says
that some reached branch has a result, not that every intermediate branch does. Per-branch
(staged) must-success is the hypothesis of `mustTriple_bind`: a `MustTriple` for each stage.
It is sufficient for the flat conclusion but not implied by it (`mustTriple_bind_not_staged`).
Neither form proves termination, because `Catastrophic` erases divergence. -/
def MustTriple (P : σ → Prop) (f : σ → Catastrophic τ) (Q : τ → Prop) : Prop :=
  ∀ s, P s → mustWp Q (f s)

end Catastrophic

end Silmaril.Relational.UB
