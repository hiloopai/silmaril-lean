module

public import Silmaril.Semantics.Relational.UB.Defs

/-!
# Sequencing catastrophic UB

`Catastrophic α = WithTop (Set α)` is the canonical powerset-with-top carrier. This file adds
its sequencing operations as named functions rather than a global `Monad` instance on
`WithTop`, whose other instances would overlap.

`bind x k` is `⊤` when `x` is `⊤` or some *reachable* successor `k a` (with `a ∈ x`) is `⊤`;
otherwise it is the union of the ordinary successor sets. An empty defined set reaches no
continuation, so `bind ↑∅ k = ↑∅` even when every `k a` is `⊤`.

The explicit model sequences results and UB reasons separately. `Explicit.bind` keeps the
reasons of the first stage and of every reachable second stage. Collapse respects the two
binds (`Explicit.collapse_bind`): any possible reason takes precedence.

This carrier has no intrinsic divergence outcome; an empty defined set only means that no
ordinary result is recorded. An application can encode divergence in its `Result` type.
Trace-level semantics keep their own divergence treatment.
-/

@[expose] public section

namespace Silmaril.Relational.UB

namespace Catastrophic

variable {α β γ : Type*}

/-- The deterministic, defined outcome `a`. -/
def pure (a : α) : Catastrophic α := defined {a}

/-- Sequence a catastrophic set with a continuation. Only continuations at recorded results
are reached; a reached `⊤` makes the whole result `⊤`. -/
noncomputable def bind : Catastrophic α → (α → Catastrophic β) → Catastrophic β
  | ⊤, _ => ⊤
  | (s : Set α), k => by
    classical
    exact if ∃ a ∈ s, k a = ⊤ then ⊤ else defined (⋃ a ∈ s, (k a).forget)

/-- Flatten a set of catastrophic sets. -/
noncomputable def join (x : Catastrophic (Catastrophic α)) : Catastrophic α := bind x id

/-- Apply an ordinary function to every defined result. -/
noncomputable def map (f : α → β) (x : Catastrophic α) : Catastrophic β := bind x (pure ∘ f)

end Catastrophic

namespace Explicit

variable {α β Reason : Type*}

/-- Sequence explicit models: results of the reached continuations, together with the first
stage's reasons and the reasons of every reached continuation. -/
def bind (x : Explicit α Reason) (k : α → Explicit β Reason) : Explicit β Reason :=
  (⋃ a ∈ x.results, (k a).results, x.reasons ∪ ⋃ a ∈ x.results, (k a).reasons)

end Explicit

end Silmaril.Relational.UB
