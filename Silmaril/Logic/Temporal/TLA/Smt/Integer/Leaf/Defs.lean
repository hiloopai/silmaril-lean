module

public import Silmaril.Logic.Temporal.TLA.Smt.Integer.Defs
public import Silmaril.Logic.Temporal.TLA.LeafScope.Defs

/-! # A scoped `BY ONLY` leaf of an integer TLA+ theorem

The typed integer bridge certifies an `Obligation`: every listed hypothesis is a premise. A
TLA+ proof leaf `BY ONLY f₁, …, fₙ` may use fewer facts than its theorem states. This module
selects, from a theorem's context, exactly the facts such a leaf can use, so that typing,
encoding and certificates see only those.

**Two contexts.** The *syntactic domain context* of a theorem is every constant it can name:
module `CONSTANT`s and the theorem's `NEW` declarations. Resolution and level checking need
all of it, and it is not a list of facts. The *usable fact context* of a leaf is the list of
formulas the leaf may assume. For `BY ONLY` it consists of

* each cited fact: a labelled hypothesis `T!lab` of the theorem `T` being proved, or a
  named module `ASSUME` that precedes `T`;
* the domain formula `c \in S` of each `NEW c \in S` of `T`, which stays usable under `ONLY`.

Unlabelled hypotheses, uncited hypotheses and assumptions, and unnamed assumptions are not
usable. This follows TLA+2 §§7.2.2, 7.3 and 7.4.1: the hypotheses of a named theorem are
usable only by citation, `ONLY` drops everything except the cited facts, and declaration
domains survive `ONLY` (tlapm's `Forget` at the pinned commit hides facts, not declaration
domains). The rules are not restated here: the origins, citations, retention and unique
resolution are those of `LeafScope`, which `ProofFrontEnd` applies to the same citations.

`Integer.context`, which assigns sorts, reads only the obligation it is given. `obligation`
passes it the usable fact context, so a constant typed only by an uncited `x \in Int` has no
sort and the leaf is refused.

**What cannot be expressed.** A `Citation` names only a labelled hypothesis of the theorem
or a named assumption. A citation of an earlier theorem (an unproved statement here), a
proof step, a definition (`DEF`), and leaves that are `OBVIOUS`, `OMITTED`, missing, plain
`BY` or structured have no representation as a `ByOnly`; the source front end reports them as
unresolved. A plain `BY` leaf is a `Scoped` leaf (below), which a client reads only where its
`LeafScope.LeafPolicy` allows. A citation must name exactly one fact (`check`), so a misspelt or missing label
is an error rather than a silently smaller context.
-/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf

open Resolution DataElab DataElab.Tagged
open Data.Tagged (Value)
open LeafScope (Origin Citation)

universe u

/-- A formula of a theorem's context and how it can be used. -/
structure Fact where
  origin : Origin
  term : Term
  deriving Repr

/-- A named theorem: its context in source order (preceding module assumptions, then its own
hypotheses) and its goal. -/
structure Statement where
  name : String
  facts : List Fact
  goal : Term
  deriving Repr

/-- The theorem's judgment: every fact of its context is a premise. -/
def Statement.obligation (s : Statement) : Obligation := ⟨s.facts.map (·.term), s.goal⟩

/-- A `BY ONLY` leaf that proves the goal of `statement` from `citations`. -/
structure ByOnly where
  statement : Statement
  citations : List Citation
  deriving Repr

/-- The usable fact context, in source order: the shared `BY ONLY` rule
(`LeafScope.usableFacts`) keeps the declaration domains and the cited facts. -/
def ByOnly.usable (leaf : ByOnly) : List Fact :=
  LeafScope.usableFacts (·.origin) true leaf.statement.name leaf.citations leaf.statement.facts

inductive Error where
  /-- The citation names no fact, for example a missing label or a hypothesis of another
  theorem. -/
  | unresolved (citation : Citation)
  /-- The citation names more than one fact. -/
  | ambiguous (citation : Citation)
  /-- The encoder refused the usable obligation. -/
  | encoding (error : Integer.Error)
  deriving DecidableEq, Repr

/-- Each citation names exactly one fact (`LeafScope.checkCitations`). -/
def ByOnly.check (leaf : ByOnly) : Except Error Unit :=
  (LeafScope.checkCitations (·.origin) leaf.statement.name leaf.citations
    leaf.statement.facts).mapError fun
    | .unresolved c => .unresolved c
    | .ambiguous c => .ambiguous c

/-- The leaf's obligation: the usable fact context and the theorem's goal. -/
def ByOnly.obligation (leaf : ByOnly) : Except Error Obligation := do
  leaf.check
  return ⟨leaf.usable.map (·.term), leaf.statement.goal⟩

/-- The leaf's judgment: the usable facts entail the goal, in one policy. -/
def ByOnly.Valid (leaf : ByOnly) (policy : Policy.{u}) : Prop :=
  ∀ v : Valuation Value.{u}, (∀ f ∈ leaf.usable, Holds policy v f.term) →
    Holds policy v leaf.statement.goal

/-- Admit the leaf's obligation with the typed encoder. -/
def ByOnly.admit (leaf : ByOnly) : Except Error Admitted := do
  let o ← leaf.obligation
  (Integer.admit o).mapError .encoding

/-! ## Leaves with an explicit selection

`ByOnly` is the `BY ONLY` reading. `Scoped` records the leaf's `ONLY` flag, so that a client
that reads plain `BY f₁, …, fₙ` (`only = false`) gets the selection of the shared rule for it:
the cited facts, the declaration domains and the facts the context makes usable
(`LeafScope.mem_usableFacts_plain`; in a theorem's own context, `SUFFICES` assertions). The
citations are checked as for `ByOnly`, and typing, encoding and certificates again see only
the usable facts. A `ByOnly` leaf is the `Scoped` leaf with `only = true`
(`ByOnly.toScoped`). -/

/-- A `BY` leaf, with `ONLY` or without, that proves the goal of `statement` from
`citations`. -/
structure Scoped where
  statement : Statement
  only : Bool
  citations : List Citation
  deriving Repr

/-- The `BY ONLY` leaf as a `Scoped` leaf. -/
def ByOnly.toScoped (leaf : ByOnly) : Scoped := ⟨leaf.statement, true, leaf.citations⟩

/-- The usable fact context, in source order, by the shared rule for the leaf's `ONLY`
flag (`LeafScope.usableFacts`). -/
def Scoped.usable (leaf : Scoped) : List Fact :=
  LeafScope.usableFacts (·.origin) leaf.only leaf.statement.name leaf.citations
    leaf.statement.facts

/-- Each citation names exactly one fact (`LeafScope.checkCitations`). -/
def Scoped.check (leaf : Scoped) : Except Error Unit :=
  (LeafScope.checkCitations (·.origin) leaf.statement.name leaf.citations
    leaf.statement.facts).mapError fun
    | .unresolved c => .unresolved c
    | .ambiguous c => .ambiguous c

/-- The leaf's obligation: the usable fact context and the theorem's goal. -/
def Scoped.obligation (leaf : Scoped) : Except Error Obligation := do
  leaf.check
  return ⟨leaf.usable.map (·.term), leaf.statement.goal⟩

/-- The leaf's judgment: the usable facts entail the goal, in one policy. -/
def Scoped.Valid (leaf : Scoped) (policy : Policy.{u}) : Prop :=
  ∀ v : Valuation Value.{u}, (∀ f ∈ leaf.usable, Holds policy v f.term) →
    Holds policy v leaf.statement.goal

/-- Admit the leaf's obligation with the typed encoder. -/
def Scoped.admit (leaf : Scoped) : Except Error Admitted := do
  let o ← leaf.obligation
  (Integer.admit o).mapError .encoding

end Silmaril.Logic.Temporal.TLA.Smt.Integer.Leaf
