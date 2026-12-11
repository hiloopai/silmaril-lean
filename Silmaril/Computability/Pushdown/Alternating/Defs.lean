module

public import Silmaril.Computability.Pushdown.Defs

/-!
# Alternating generalized pushdown automata

An alternating pushdown automaton branches both existentially and universally. This
module adds alternation on top of the transition data of
`Silmaril.Computability.Pushdown`: the same `Transition` — a source state, an optional
input symbol (`none` is an ε-move), a stack prefix `pop` to consume, a target state and a
stack prefix `push` to produce — and the same `Config`, `Transition.Applies` and final
conditions. Only the way successors are quantified is new. Alternation is due to Chandra,
Kozen and Stockmeyer (*Alternation*, JACM 28(1), 1981, 114–133); the pushdown case is
Ladner, Lipton and Stockmeyer (*Alternating Pushdown and Stack Automata*, SIAM J. Comput.
13(1), 1984, 135–155).

## The branching form

The automaton offers two kinds of move at a configuration.

* An **existential transition** is a plain `Transition`: the automaton may take it.
* A **universal branching group** (`Universal`) is a source state together with a list of
  members. Taking the group commits the automaton to *every* member at once: each member
  must apply, and the automaton must accept from each resulting configuration.

This is the AND–OR (`∃∀`) presentation of alternation: choose one group, then satisfy all
of its members. It is *not* the state-partitioned presentation of Chandra–Kozen–Stockmeyer
and Ladner–Lipton–Stockmeyer, in which each control state is labelled `∃` or `∀` and the
universal group at a `∀` state is implicitly "all transitions that apply there". The group
form makes the universal group explicit data, which is what lets the empty group below be
written down. **No equivalence between the two presentations is formalized here**, and the
state-partitioned model is not defined; see
[docs/projects/computability/pushdown-alternating.md](../../../../docs/projects/computability/pushdown-alternating.md).

A group's `source` is what makes a group usable at a configuration. For a group with
members, `source` is redundant — every member's own `Transition.source` must equal the
state too, so a group whose `source` disagrees with its members is simply unusable. For a
group with **no** members, `source` is the only thing that says where the group applies,
and it is the whole point of carrying the field.

## Conventions

These hold of every statement in this module and are stated once, here. The input-head and
stack conventions are inherited unchanged from `Silmaril.Computability.Pushdown`: a
configuration holds the *unread suffix* of the word with the head on its first letter, the
stack has its top at the head, and one step relates two configurations by
`Transition.Applies`.

* **One-way.** A transition relates `c.input` to `c'.input` by
  `c.input = t.read.toList ++ c'.input`, so the head only advances. Nothing re-reads a
  letter or looks past the head, and no two-way automaton is defined here. This matters
  before any complexity statement: the EXPTIME characterization in the literature is for
  *one-way* alternating pushdown automata.
* **Full input.** Acceptance uses the final conditions of the base module — `Config.Read`,
  `Config.FinalConfig`, `Config.FinalState`, `Config.EmptyStack`,
  `Config.FinalStateEmptyStack` — every one of which requires `c.input = []`. So **every
  branch** of an accepting proof tree must read the word to its end. Universal branching
  does not divide the word among the branches: each successor's unread input is a suffix of
  the configuration's (`Thms.applies_input_suffix`), and each branch must consume all of
  its own remainder.
* **Finite proof trees.** `Machine.Accepts` is an inductive predicate, so a proof of it
  *is* a finite tree: existential nodes have one child, universal nodes one child per
  member, and leaves are configurations meeting the final condition. This is the
  least-fixed-point reading of alternating acceptance. An infinite computation, in
  particular one looping on ε-moves, does not accept. No greatest-fixed-point or
  infinite-tree variant is defined.
* **Dead ends.** Acceptance holds only by one of the three constructors, so a
  configuration that is not final, at which no existential transition applies, and at
  which no universal group is usable, does **not** accept (`Thms.not_accepts_of_deadEnd`).
  A universal group is usable only when *every* member applies: one member without a
  successor makes the whole group unusable, not vacuously satisfied.
* **Empty universal choices.** A group with no members is the vacuous universal branch. Its
  `Forall₂` obligation and its "accept from every successor" obligation are both empty, so
  such a group accepts outright at its `source`, whatever the input and stack
  (`Thms.accepts_of_mem_universal_nil`). This is deliberate and it is the only vacuous
  acceptance in the model: a *dead end* at a universal state does not accept, because
  there is no implicit group. In the state-partitioned presentation the two coincide — a
  `∀` state with no applicable transition accepts — so this is a real difference between
  the presentations and a reason the two are not claimed equivalent.
* **Nondeterminism is the existential part.** With no universal groups the model is the
  ordinary nondeterministic automaton of the base module, and
  `Thms.accepts_ofNondeterministic_iff` proves exactly that.
-/

@[expose] public section

namespace Silmaril.Computability.Pushdown.Alternating

universe u v w

variable {Q : Type u} {T : Type v} {Γ : Type w}

/-! ## Machines -/

/-- A universal branching group: at `source`, the automaton branches into every member at
once and must accept from each resulting configuration. A group with no members is the
vacuous universal branch, which accepts at `source` outright. -/
structure Universal (Q : Type u) (T : Type v) (Γ : Type w) where
  /-- The control state at which the group may be taken. -/
  source : Q
  /-- The transitions the group branches into, all of which must be taken. -/
  members : List (Transition Q T Γ)
  deriving DecidableEq, Repr

/-- A finite-control alternating generalized pushdown automaton: a start state, the stack
it starts on, a finite list of existential transitions and a finite list of universal
branching groups. The lists are the finite control; `Q` and `Γ` may be any types. -/
structure Machine (Q : Type u) (T : Type v) (Γ : Type w) where
  /-- The control state the machine starts in. -/
  start : Q
  /-- The stack the machine starts on, top of stack first. -/
  initialStack : List Γ
  /-- The transitions the machine may choose between. -/
  existential : List (Transition Q T Γ)
  /-- The universal branching groups the machine may choose between. -/
  universal : List (Universal Q T Γ)
  deriving Repr

namespace Machine

/-- The configuration the machine starts `w` in: the start state, the whole word unread,
the initial stack. -/
def initial (m : Machine Q T Γ) (w : List T) : Config Q T Γ := ⟨m.start, w, m.initialStack⟩

/-! ## Acceptance -/

/-- `m.Accepts accept c`: there is a finite acceptance proof tree rooted at `c`. A leaf
meets the final condition `accept`; an existential node takes one transition of the
machine; a universal node takes one of the machine's groups, which must apply in every
member, and continues from every resulting configuration. Being an inductive predicate,
this is the least such notion: an infinite computation does not accept. -/
inductive Accepts (m : Machine Q T Γ) (accept : Config Q T Γ → Prop) :
    Config Q T Γ → Prop
  /-- A leaf: the configuration meets the final condition. -/
  | final {c : Config Q T Γ} (h : accept c) : Accepts m accept c
  /-- An existential node: one transition of the machine applies and the rest of the tree
  accepts from where it leads. -/
  | existential {c c' : Config Q T Γ} (t : Transition Q T Γ) (ht : t ∈ m.existential)
      (happly : t.Applies c c') (hrest : Accepts m accept c') : Accepts m accept c
  /-- A universal node: one group of the machine is usable at the configuration — it has
  the right source and *every* member applies, with `succ` listing where the members lead
  — and the tree accepts from each of those configurations. With `g.members = []` both
  obligations are empty, which is the vacuous universal branch. -/
  | universal {c : Config Q T Γ} (g : Universal Q T Γ) (hg : g ∈ m.universal)
      (hsource : g.source = c.state) (succ : List (Config Q T Γ))
      (happly : List.Forall₂ (fun t c' => t.Applies c c') g.members succ)
      (hrest : ∀ c' ∈ succ, Accepts m accept c') : Accepts m accept c

/-- `m.AcceptsWith accept w`: the machine accepts the word `w`, from its initial
configuration, with final condition `accept`. -/
def AcceptsWith (m : Machine Q T Γ) (accept : Config Q T Γ → Prop) (w : List T) : Prop :=
  m.Accepts accept (m.initial w)

/-- The language `m` accepts with the final condition `accept`. -/
def languageWith (m : Machine Q T Γ) (accept : Config Q T Γ → Prop) : Language T :=
  {w | m.AcceptsWith accept w}

/-- The language `m` accepts by final configuration: the word read, the state in `F` and
the stack in `S`, on every branch. -/
def languageByFinalConfig (m : Machine Q T Γ) (F : Set Q) (S : Set (List Γ)) : Language T :=
  m.languageWith (Config.FinalConfig F S)

/-- The language `m` accepts by final state, on every branch. -/
def languageByFinalState (m : Machine Q T Γ) (F : Set Q) : Language T :=
  m.languageWith (Config.FinalState F)

/-- The language `m` accepts by empty stack, on every branch. -/
def languageByEmptyStack (m : Machine Q T Γ) : Language T :=
  m.languageWith Config.EmptyStack

/-- The language `m` accepts by final state and empty stack, on every branch. -/
def languageByFinalStateEmptyStack (m : Machine Q T Γ) (F : Set Q) : Language T :=
  m.languageWith (Config.FinalStateEmptyStack F)

/-! ## The finite control

`Step` forgets which quantifier produced a successor, so it describes the configurations a
proof tree can visit. `Thms.state_mem_controlStates` and
`Thms.stack_subset_stackSymbols` bound those by lists computed from the machine, which is
the sense in which the control is finite however large `Q` and `Γ` are. -/

/-- One step of the machine, forgetting the quantifier: a successor by an existential
transition, or by a member of a usable universal group. -/
def Step (m : Machine Q T Γ) (c c' : Config Q T Γ) : Prop :=
  (∃ t ∈ m.existential, t.Applies c c') ∨
    ∃ g ∈ m.universal, g.source = c.state ∧ ∃ t ∈ g.members, t.Applies c c'

/-- Zero or more steps, in any mixture of quantifiers. -/
def Reaches (m : Machine Q T Γ) : Config Q T Γ → Config Q T Γ → Prop :=
  Relation.ReflTransGen m.Step

/-- Every transition the machine can take: the existential ones and the members of the
universal groups. -/
def transitions (m : Machine Q T Γ) : List (Transition Q T Γ) :=
  m.existential ++ m.universal.flatMap Universal.members

/-- The control states the machine can be in: its start state, the endpoints of its
transitions and the sources of its groups — the last so that an empty group's state is
counted. -/
def controlStates (m : Machine Q T Γ) : List Q :=
  (m.start :: m.universal.map Universal.source) ++
    m.transitions.flatMap fun t => [t.source, t.target]

/-- The stack symbols the machine can hold: those of its initial stack and those its
transitions mention. -/
def stackSymbols (m : Machine Q T Γ) : List Γ :=
  m.initialStack ++ m.transitions.flatMap fun t => t.pop ++ t.push

/-! ## Ordinary machines as alternating ones -/

/-- An ordinary nondeterministic generalized pushdown machine read as an alternating one:
all of its transitions existential, no universal groups.
`Thms.accepts_ofNondeterministic_iff` proves this changes no acceptance, so the embedding
is conservative. -/
def ofNondeterministic (m : Pushdown.Machine Q T Γ) : Machine Q T Γ :=
  { start := m.start
    initialStack := m.initialStack
    existential := m.transitions
    universal := [] }

end Machine

/-! ## Acceptance proof trees as data

`Machine.Accepts` is an inductive predicate, so its proofs are already finite trees. `Tree`
is the same shape as data, which `Tree.check` checks by computation:
`Thms.accepts_iff_exists_tree` proves a configuration is accepted exactly when some tree
checks at it. So a concrete acceptance — universal branches included — is a finite object
that can be exhibited and checked rather than searched for. -/

/-- A finite acceptance proof tree as data: a leaf claims the final condition, an
existential node takes one transition, and a universal node takes one group with one child
per member, in the order the group lists them. A universal node whose group has no members
has no children. -/
inductive Tree (Q : Type u) (T : Type v) (Γ : Type w) where
  /-- A leaf: the configuration is claimed to meet the final condition. -/
  | leaf
  /-- An existential node: take `t`, then continue with `child`. -/
  | existential (t : Transition Q T Γ) (child : Tree Q T Γ)
  /-- A universal node: take the group `g`, then continue with one child per member. -/
  | universal (g : Universal Q T Γ) (children : List (Tree Q T Γ))

section Executable

variable [DecidableEq Q] [DecidableEq T] [DecidableEq Γ]

mutual

/-- Check a proof tree against the configuration it is rooted at: every node must name a
transition or group of the machine, every transition named must apply, and every leaf must
be final. -/
def Tree.check (m : Machine Q T Γ) (accept : Config Q T Γ → Bool) :
    Tree Q T Γ → Config Q T Γ → Bool
  | .leaf, c => accept c
  | .existential t child, c =>
      m.existential.contains t &&
        (match t.apply? c with
         | some c' => Tree.check m accept child c'
         | none => false)
  | .universal g children, c =>
      m.universal.contains g && (g.source == c.state) &&
        Tree.checkAll m accept g.members children c

/-- Check one child against each member of a universal group, from the same configuration.
A group with no members needs no children and checks outright: this is the vacuous
universal branch. The lengths must agree, so a tree cannot drop a member. -/
def Tree.checkAll (m : Machine Q T Γ) (accept : Config Q T Γ → Bool) :
    List (Transition Q T Γ) → List (Tree Q T Γ) → Config Q T Γ → Bool
  | [], [], _ => true
  | [], _ :: _, _ => false
  | _ :: _, [], _ => false
  | t :: ts, τ :: τs, c =>
      (match t.apply? c with
       | some c' => Tree.check m accept τ c'
       | none => false) && Tree.checkAll m accept ts τs c

end

/-- Check a candidate acceptance of the word `w`. -/
def Machine.acceptsWith (m : Machine Q T Γ) (accept : Config Q T Γ → Bool) (w : List T)
    (τ : Tree Q T Γ) : Bool :=
  Tree.check m accept τ (m.initial w)

end Executable

end Silmaril.Computability.Pushdown.Alternating
