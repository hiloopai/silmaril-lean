module

public import Silmaril.Semantics.Relational.UB.Bind.Defs

/-!
# Weakest preconditions over catastrophic UB

Two separate predicate transformers on `Catastrophic α`:

* `wp Q x`: safety-sensitive, demonic and liberal. `x` is not `⊤` (no possible UB) and every
  recorded result satisfies `Q`. The empty defined set passes vacuously.
* `nonemptyWp Q x`: flat nonempty success. In addition the *final* recorded result set is
  nonempty. It says nothing about intermediate stages.

`wp` composes through `bind` exactly (`wp_bind`). The flat `nonemptyWp` of a bind is existential
over the reached continuations (`nonemptyWp_bind_iff`). The separate, stronger per-branch
premise is `stagedNonemptyWp Q x k`: every result of `x` has a continuation with flat nonempty
success. It implies the flat property of the bind (`nonemptyWp_bind_of_staged`) but is not
implied by it (`nonemptyWp_bind_not_staged`).

This carrier has no intrinsic divergence outcome. When a projection into it erases divergence,
neither WP proves termination: a nonempty result set does not exclude a diverging run. An
application can instead encode divergence in its `Result` type. These transformers do not
change the divergence treatment of trace semantics.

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

variable {α β σ τ : Type*}

/-- Demonic liberal WP: no possible UB, and every recorded result satisfies `Q`. -/
def wp (Q : α → Prop) : Catastrophic α → Prop
  | ⊤ => False
  | (s : Set α) => ∀ a ∈ s, Q a

/-- Flat nonempty-success WP: no possible UB, at least one recorded result, and every recorded
result satisfies `Q`. Only the final result set is constrained. -/
def nonemptyWp (Q : α → Prop) : Catastrophic α → Prop
  | ⊤ => False
  | (s : Set α) => s.Nonempty ∧ ∀ a ∈ s, Q a

/-- Staged (per-branch) nonempty success of `bind x k`: `x` has flat nonempty success and every
one of its results `a` has `nonemptyWp Q (k a)`. Stronger than `nonemptyWp Q (bind x k)`. -/
def stagedNonemptyWp (Q : β → Prop) (x : Catastrophic α) (k : α → Catastrophic β) : Prop :=
  nonemptyWp (fun a => nonemptyWp Q (k a)) x

/-- Partial-correctness triple with UB safety: from every input satisfying `P`, `f` has no
possible UB and every result satisfies `Q`. -/
def Triple (P : σ → Prop) (f : σ → Catastrophic τ) (Q : τ → Prop) : Prop :=
  ∀ s, P s → wp Q (f s)

/-- Flat nonempty-success triple: in addition every admitted input has at least one result.

This is *flat*: it constrains only the final result set of `f s`. If `f` is a bind, it says
that some reached branch has a result, not that every intermediate branch does. Per-branch
(staged) nonempty success is the pair of hypotheses of `nonemptyTriple_bind`, a
`NonemptyTriple` for each stage. It is sufficient for the flat conclusion but not implied by
it (`nonemptyTriple_bind_not_staged`).
This carrier has no intrinsic divergence outcome; when a projection erases divergence, neither
form proves termination. An application can encode divergence in its `Result` type. -/
def NonemptyTriple (P : σ → Prop) (f : σ → Catastrophic τ) (Q : τ → Prop) : Prop :=
  ∀ s, P s → nonemptyWp Q (f s)

end Catastrophic

end Silmaril.Relational.UB
