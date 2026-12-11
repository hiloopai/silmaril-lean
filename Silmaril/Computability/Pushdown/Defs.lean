module

public import Mathlib.Computability.Language
public import Mathlib.Logic.Relation

/-!
# Nondeterministic generalized pushdown automata

A *generalized* pushdown automaton has a finite control, a one-way read-only input head
and a stack. One transition names a source state, an optional input symbol, a stack
prefix to consume, a target state and a stack prefix to produce. Both stack prefixes are
arbitrary finite words, so a transition replaces a multi-symbol top of stack by another
multi-symbol word; the classical "pop one symbol, push a word" automaton is the case
`pop.length = 1`. A transition whose input symbol is `none` is an ε-move: the head does
not advance. This is the generalized pushdown automaton of Hopcroft and Ullman
(*Introduction to Automata Theory, Languages, and Computation*, Addison-Wesley, 1979,
Chapter 5) and of Autebert, Berstel and Boasson (*Context-Free Languages and Pushdown
Automata*, in Rozenberg and Salomaa, eds., *Handbook of Formal Languages*, Volume 1,
Springer, 1997, Section 2).

Neither Mathlib nor CSLib carries a pushdown model. Mathlib has `DFA`, `NFA`,
`εNFA` and `ContextFreeGrammar`, with no automaton for the context-free side; CSLib has
`Cslib.Computability.Automata` (`DA`, `NA`, `EpsilonNA`, two-way nondeterministic
automata, transducers and the acceptor interface) and `Cslib.Computability.Machines.Turing`,
with nothing between the two. The model is therefore defined here, over Mathlib's
`Symbol`, `ContextFreeGrammar` and `Language` so that the grammar bridge in
`Silmaril.Computability.Pushdown.Grammar` relates this automaton to Mathlib's
context-free languages and not to a private notion of one.

## Conventions

These are the conventions every statement in this topic uses. They are stated once, here.

* **Input head.** A configuration holds the *unread suffix* `input` of the word. The head
  sits on its first letter; reading `a` means `input = a :: input'`. Equivalently, after
  `k` steps that read a letter the configuration holds `w.drop k`. A transition's
  `read = none` is an ε-move and leaves `input` unchanged, `read = some a` advances the
  head over one `a`. Uniformly, `c.input = t.read.toList ++ c'.input`. Nothing in the
  model can inspect the letters already read, re-read a letter, or look ahead past the
  head: this is a one-way input head.
* **Stack.** The stack is a list with its **top at the head**. A transition consumes
  `pop` and produces `push`, both read top-first: the step applies exactly when
  `c.stack = t.pop ++ rest` for some `rest`, and then `c'.stack = t.push ++ rest`. An
  empty `pop` pushes without consuming (and so applies to the empty stack as well), an
  empty `push` consumes without producing.
* **Acceptance.** A word is accepted when **the whole word is read** — the head has
  passed its last letter, `c.input = []` — in a configuration satisfying the final
  condition. `Config.FinalConfig F S` is the general final condition: the word is read,
  the control state lies in `F` and the stack lies in `S`. Acceptance by final state
  (`F` arbitrary, any stack) and acceptance by empty stack (any state, stack `[]`) are
  the two standard instances, and `Thms` proves they are instances. A run that reads only
  a prefix of the word, or that reaches a final state with input left, does **not**
  accept: there is no partial or prefix acceptance here. Acceptance is "some reachable
  configuration is final", not "the machine halts in a final configuration": a machine
  whose transitions have an empty `pop` can keep stepping after its stack is empty, and
  `languageByEmptyStack` accepts it anyway. The two readings coincide for a machine whose
  every transition pops something, which includes `Grammar.ofRules`.
* **Nondeterminism.** Acceptance is existential over runs: `w` is accepted when *some*
  run from the initial configuration ends in a final one. No run is required to exist for
  every word, no run is required to be maximal, and divergence is not observed.
* **Finite control.** A machine carries a finite `List` of transitions, so the control it
  can use is finite even when `Q` is not: `Thms.state_mem_controlStates` and
  `Thms.stack_subset_stackSymbols` bound the reachable control states and stack symbols
  by lists computed from the machine.

## Finite witnesses

A run is a finite list of transitions, replayed by `replay`. `Transition.apply?` is the
executable one-step action, `Thms.apply?_eq_some_iff` proves it is exactly `Applies`, and
`Thms.reaches_iff_exists_witness` proves that `Machine.Reaches` holds exactly when some
witness list of the machine's own transitions replays from one configuration to the other.
`Machine.acceptsWith` is the resulting Boolean acceptance check on a candidate witness,
proved equivalent to membership in the language by
`Thms.mem_languageWith_iff_exists_witness`. So a concrete acceptance is a finite object
that can be exhibited and checked by computation rather than by a proof search.

## What is not here

Acceptance by empty stack and acceptance by final state are **not** proved to define the
same languages, there is no pushdown-to-grammar direction, no deterministic pushdown
automaton, and no closure property. There is also no alternating or conjunctive model and
no connection to `Silmaril.Computability.Complexity`: the generalized transition shape and
the separation of the final condition from the machine are meant to be reused by a later
alternating automaton, but nothing here asserts a characterization of any complexity
class. See [docs/projects/computability/pushdown.md](../../../docs/projects/computability/pushdown.md) for the
intended targets and their literature.
-/

@[expose] public section

namespace Silmaril.Computability.Pushdown

universe u v w

variable {Q : Type u} {T : Type v} {Γ : Type w}

/-! ## Transitions -/

/-- One transition of a generalized pushdown automaton: from `source`, optionally reading
one input symbol, replace the stack prefix `pop` by the stack prefix `push` and enter
`target`. Both stack words are read top of stack first. `read = none` is an ε-move. -/
structure Transition (Q : Type u) (T : Type v) (Γ : Type w) where
  /-- The control state the transition leaves. -/
  source : Q
  /-- The input symbol the head reads, or `none` for an ε-move. -/
  read : Option T
  /-- The stack prefix the transition consumes, top of stack first. -/
  pop : List Γ
  /-- The control state the transition enters. -/
  target : Q
  /-- The stack prefix the transition produces, top of stack first. -/
  push : List Γ
  deriving DecidableEq, Repr

/-- A nondeterministic generalized pushdown automaton: a start state, the stack it starts
on, and a finite list of transitions. The list is the finite control; `Q` and `Γ` may be
any types. -/
structure Machine (Q : Type u) (T : Type v) (Γ : Type w) where
  /-- The control state the machine starts in. -/
  start : Q
  /-- The stack the machine starts on, top of stack first. -/
  initialStack : List Γ
  /-- The transitions the machine may use, in no particular order and possibly with
  repetitions. -/
  transitions : List (Transition Q T Γ)
  deriving Repr

/-- A configuration: the control state, the part of the input word not yet read (the head
sits on its first letter) and the stack (top at the head). -/
structure Config (Q : Type u) (T : Type v) (Γ : Type w) where
  /-- The current control state. -/
  state : Q
  /-- The unread suffix of the input word; the head is on its first letter. -/
  input : List T
  /-- The stack, top of stack first. -/
  stack : List Γ
  deriving DecidableEq, Repr

/-! ## The step relation -/

/-- `t.Applies c c'`: the transition `t` takes the configuration `c` to `c'`. The source
and target states match, the head advances over `t.read` (over nothing, for an ε-move),
and the stack top `t.pop` is replaced by `t.push` above an untouched remainder. -/
structure Transition.Applies (t : Transition Q T Γ) (c c' : Config Q T Γ) : Prop where
  /-- The transition leaves the state the configuration is in. -/
  source : c.state = t.source
  /-- The transition enters the state the next configuration is in. -/
  target : c'.state = t.target
  /-- The head advances over the symbol the transition reads, over nothing for an
  ε-move. -/
  read : c.input = t.read.toList ++ c'.input
  /-- The transition replaces the stack top `t.pop` by `t.push`, above a remainder it
  does not touch. -/
  stack : ∃ rest, c.stack = t.pop ++ rest ∧ c'.stack = t.push ++ rest

namespace Machine

/-- One step of the machine: some transition of its finite control applies. -/
def Step (m : Machine Q T Γ) (c c' : Config Q T Γ) : Prop :=
  ∃ t ∈ m.transitions, t.Applies c c'

/-- Zero or more steps. -/
def Reaches (m : Machine Q T Γ) : Config Q T Γ → Config Q T Γ → Prop :=
  Relation.ReflTransGen m.Step

/-- The configuration the machine starts `w` in: the start state, the whole word unread,
the initial stack. -/
def initial (m : Machine Q T Γ) (w : List T) : Config Q T Γ := ⟨m.start, w, m.initialStack⟩

/-! ## Acceptance -/

end Machine

/-- The word is read exactly: the head has passed its last letter. Every final condition
below includes this, so no prefix of a word is accepted in its place. -/
def Config.Read (c : Config Q T Γ) : Prop := c.input = []

/-- The general final condition: the word is read, the control state lies in `F` and the
stack lies in `S`. -/
def Config.FinalConfig (F : Set Q) (S : Set (List Γ)) (c : Config Q T Γ) : Prop :=
  c.Read ∧ c.state ∈ F ∧ c.stack ∈ S

/-- Acceptance by final state: the word is read in a state of `F`, with any stack. -/
def Config.FinalState (F : Set Q) (c : Config Q T Γ) : Prop := c.Read ∧ c.state ∈ F

/-- Acceptance by empty stack: the word is read with the stack empty, in any state. -/
def Config.EmptyStack (c : Config Q T Γ) : Prop := c.Read ∧ c.stack = []

/-- Acceptance by final state *and* empty stack. -/
def Config.FinalStateEmptyStack (F : Set Q) (c : Config Q T Γ) : Prop :=
  c.Read ∧ c.state ∈ F ∧ c.stack = []

namespace Machine

/-- `m.AcceptsWith accept w`: some run of `m` on `w` ends in a configuration satisfying
`accept`. Acceptance is existential over runs. -/
def AcceptsWith (m : Machine Q T Γ) (accept : Config Q T Γ → Prop) (w : List T) : Prop :=
  ∃ c, m.Reaches (m.initial w) c ∧ accept c

/-- The language `m` accepts with the final condition `accept`. -/
def languageWith (m : Machine Q T Γ) (accept : Config Q T Γ → Prop) : Language T :=
  {w | m.AcceptsWith accept w}

/-- The language `m` accepts by final configuration: the word read, the state in `F` and
the stack in `S`. -/
def languageByFinalConfig (m : Machine Q T Γ) (F : Set Q) (S : Set (List Γ)) : Language T :=
  m.languageWith (Config.FinalConfig F S)

/-- The language `m` accepts by final state. -/
def languageByFinalState (m : Machine Q T Γ) (F : Set Q) : Language T :=
  m.languageWith (Config.FinalState F)

/-- The language `m` accepts by empty stack. -/
def languageByEmptyStack (m : Machine Q T Γ) : Language T :=
  m.languageWith Config.EmptyStack

/-- The language `m` accepts by final state and empty stack. -/
def languageByFinalStateEmptyStack (m : Machine Q T Γ) (F : Set Q) : Language T :=
  m.languageWith (Config.FinalStateEmptyStack F)

/-! ## The finite control -/

/-- The control states the machine can be in: its start state and the endpoints of its
transitions. `Thms.state_mem_controlStates` shows a reachable configuration's state is
one of these, so the control is finite however large `Q` is. -/
def controlStates (m : Machine Q T Γ) : List Q :=
  m.start :: m.transitions.flatMap fun t => [t.source, t.target]

/-- The stack symbols the machine can hold: those of its initial stack and those its
transitions mention. -/
def stackSymbols (m : Machine Q T Γ) : List Γ :=
  m.initialStack ++ m.transitions.flatMap fun t => t.pop ++ t.push

end Machine

/-! ## Finite witnesses

A witness is the list of transitions a run uses. `replay` executes one, `Machine.IsWitness`
says every transition in it belongs to the machine, and `Thms.reaches_iff_exists_witness`
proves the two readings of a run agree. -/

/-- Frame a configuration: leave more input unread after it and more stack below it.
`Thms.Transition.Applies.frame` and `Thms.Machine.Reaches.frame` say a run is unaffected.
They are stated for reuse; no construction in this topic uses them yet. -/
def Config.frame (c : Config Q T Γ) (w : List T) (β : List Γ) : Config Q T Γ :=
  ⟨c.state, c.input ++ w, c.stack ++ β⟩

section Executable

variable [DecidableEq Q] [DecidableEq T] [DecidableEq Γ]

/-- The executable one-step action of a transition: the unique configuration it leads to
from `c`, or `none` when it does not apply. `Thms.apply?_eq_some_iff` proves this is
exactly `Transition.Applies`. -/
def Transition.apply? (t : Transition Q T Γ) (c : Config Q T Γ) :
    Option (Config Q T Γ) :=
  if c.state = t.source ∧ t.read.toList <+: c.input ∧ t.pop <+: c.stack then
    some ⟨t.target, c.input.drop t.read.toList.length,
      t.push ++ c.stack.drop t.pop.length⟩
  else
    none

/-- Replay a witness from `c`: apply its transitions in order, failing as soon as one does
not apply. -/
def replay : List (Transition Q T Γ) → Config Q T Γ → Option (Config Q T Γ)
  | [], c => some c
  | t :: ts, c => (t.apply? c).bind (replay ts)

namespace Machine

/-- `m.IsWitness ts`: every transition of the witness is one of the machine's. -/
def IsWitness (m : Machine Q T Γ) (ts : List (Transition Q T Γ)) : Prop :=
  ∀ t ∈ ts, t ∈ m.transitions

/-- Executable form of `IsWitness`. -/
def isWitness (m : Machine Q T Γ) (ts : List (Transition Q T Γ)) : Bool :=
  ts.all fun t => m.transitions.contains t

/-- Check a candidate acceptance of `w`: `ts` is a witness of the machine's own
transitions, it replays from the initial configuration of `w`, and the configuration it
replays to is final for `accept`. `Thms.mem_languageWith_iff_exists_witness` proves this
Boolean check characterizes the accepted words. -/
def acceptsWith (m : Machine Q T Γ) (accept : Config Q T Γ → Bool) (w : List T)
    (ts : List (Transition Q T Γ)) : Bool :=
  m.isWitness ts &&
    match replay ts (m.initial w) with
    | some c => accept c
    | none => false

/-- The Boolean final condition for acceptance by empty stack. -/
def emptyStackCheck (c : Config Q T Γ) : Bool := c.input.isEmpty && c.stack.isEmpty

end Machine

end Executable

end Silmaril.Computability.Pushdown
