# Alternating pushdown automata

An alternating pushdown automaton branches both existentially and universally. This topic
adds alternation on top of the transition data of
[the pushdown model](pushdown.md): the same `Transition` — a source state, an optional
input symbol (`none` is an ε-move), a stack prefix `pop` to consume, a target state and a
stack prefix `push` to produce — and the same `Config`, `Transition.Applies` and final
conditions. Only the way successors are quantified is new.

[`Alternating.Defs`](../../../Silmaril/Computability/Pushdown/Alternating/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pushdown/Alternating/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pushdown/Alternating/Examples.lean)

## The branching form, and which one it is

The automaton offers two kinds of move.

* An **existential transition** is a plain `Transition` the automaton may take.
* A **universal branching group** (`Universal`) is a source state together with a list of
  members. Taking the group commits the automaton to *every* member at once: each member
  must apply, and the automaton must accept from each resulting configuration.

This is the AND–OR (`∃∀`) presentation: choose one group, then satisfy all of its members.
It is **not** the state-partitioned presentation of Chandra–Kozen–Stockmeyer and
Ladner–Lipton–Stockmeyer, in which each control state carries a label `∃` or `∀` and the
universal group at a `∀` state is implicitly "every transition that applies there". The
group form makes the universal group explicit data, which is what lets the empty group be
written down at all.

**The two presentations are not equivalent as formalized, and no equivalence is claimed.**
They differ exactly at dead ends: in the state-partitioned model a `∀` state at which no
transition applies accepts vacuously, because the implicit group is empty; here a dead end
rejects, and vacuous acceptance is available only through an explicit group with no
members. Relating the two would mean defining the state-partitioned model and proving a
simulation, which this topic does not do. Anything quoted below from the literature is
about the literature's model, not about this one.

A group's `source` is what makes it usable at a configuration. For a group with members it
is redundant — `Transition.Applies` already forces every member's own `source` to be the
current state (`source_eq_of_forall₂`), so a group whose `source` disagrees with its
members is simply unusable. For a group with no members `source` is the only thing that
says where the group applies, and that is the point of the field.

## Conventions

The input-head and stack conventions are inherited unchanged from
[the base model](pushdown.md): a configuration holds the *unread suffix* of the word with
the head on its first letter, the stack has its top at the head, and a step is
`Transition.Applies`.

**One-way.** A transition relates the two configurations by
`c.input = t.read.toList ++ c'.input`, so the head only advances; nothing re-reads a letter
or looks past it. `applies_input_suffix` records that a successor's unread input is a
suffix of the configuration's. **No two-way automaton is defined in this library.** This
matters before any complexity statement: the characterizations below are for one-way
devices, and the two-way and stack-automaton variants in the same literature characterize
*larger* classes.

**Full input, on every branch.** Acceptance uses the base module's final conditions —
`Config.Read`, `Config.FinalConfig`, `Config.FinalState`, `Config.EmptyStack`,
`Config.FinalStateEmptyStack` — every one of which requires `c.input = []`. So every leaf
of an accepting tree has read its word to the end. Universal branching does not divide the
word among the branches: each branch continues on a suffix of the same remainder and must
consume all of it. Members of one group may read different amounts (one may be an ε-move
while another reads a letter), so branches can be at different positions; what no branch
gets is input the others never had.

**Finite proof trees.** `Machine.Accepts` is an inductive predicate, so a proof of it *is*
a finite tree: a leaf is a final configuration, an existential node has one child, and a
universal node has one child per member. This is the least-fixed-point reading of
alternating acceptance, so an infinite computation — in particular an ε-move loop — does
not accept. No greatest-fixed-point or infinite-tree variant is defined.

`Tree` is the same shape as data and `Tree.check` checks it by computation;
`accepts_iff_exists_tree` proves a configuration is accepted exactly when some tree checks
at it. The checker bounds nothing, so a *failed* check of one tree says nothing about the
configuration: there is no decision procedure and no rejection in these theorems. A
rejection has to be proved, as the two examples below do.

**Dead ends reject.** Acceptance holds only by one of the three constructors, so a
configuration that is not final, at which no existential transition applies, and at which
no universal group is usable, does not accept: `Machine.not_accepts_of_deadEnd`, and
`Machine.not_accepts_of_apply?_eq_none` with the obligations as `apply?` equations that
`decide` discharges for a concrete machine. A universal group is usable only when *every*
member applies; one stuck member makes the whole group unusable
(`not_usable_of_member_stuck`) rather than vacuously satisfied.

**Empty universal choices.** A group with no members is the vacuous universal branch. Both
of its obligations are empty, so it accepts at its `source` outright, whatever the input
and the stack: `Machine.accepts_of_mem_universal_nil`. This is the only vacuous acceptance
in the model, and it is reachable only by writing the empty group down. The contrast with
the previous paragraph is the whole difference from the state-partitioned presentation, and
`Examples.vacuous_accepts` and `Examples.universalDeadEnd_not_accepts` exhibit both sides
of it.

**Nondeterminism is the existential part.** See the embedding below.

## The conservative embedding of ordinary pushdown automata

`Machine.ofNondeterministic` reads a `Pushdown.Machine` as an alternating one: all of its
transitions existential, no universal groups. Then

```
Machine.accepts_ofNondeterministic_iff :
  (Machine.ofNondeterministic m).Accepts accept c ↔ ∃ c', m.Reaches c c' ∧ accept c'
```

is an iff, so acceptance is *exactly* the base module's existential acceptance — not merely
contained in it either way. `Machine.languageWith_ofNondeterministic` gives
`(ofNondeterministic m).languageWith accept = m.languageWith accept` for every final
condition, with the empty-stack, final-state and final-configuration instances spelled out.
The embedding is therefore conservative: reading an ordinary automaton as an alternating one
changes no accepted language.

`Examples.nestedApda` and `Examples.languageByEmptyStack_nestedApda` put this to work on
the automaton the [grammar bridge](pushdown.md) builds from `S → a S b | ε`: read as an
alternating machine with its alternation unused, it still accepts exactly `aⁿbⁿ`, and
`Examples.nested_mem_nestedLang` proves a membership in that language from a checked tree.

## Examples

[`Examples`](../../../Silmaril/Computability/Pushdown/Alternating/Examples.lean):

- `both` branches universally at `start` into two branches that each read the whole word.
  `splitTree` is its proof tree for `a a`, with one child per member, and three
  computations check it: the tree checks; the same tree with its children swapped does
  **not** check, because children must match the group member by member; and a tree with a
  child missing does not check either, because a universal node may not drop a member.
  `aa_mem_languageByFinalState` is the resulting membership.
- `vacuous_accepts`: the empty universal group accepts with the word still unread.
- `deadEnd_not_accepts`: an existential dead end rejects.
- `universalDeadEnd_not_accepts`: a universal dead end rejects too — the substantive case.
- `nestedApda`: the embedding at the context-free automaton, as above.

## Before any EXPTIME statement: what the literature says, and about what

This library proves **nothing** about EXPTIME, and nothing below is formalized. The
statements are recorded so that a later bridge targets the right one, and they are
statements about the models in those papers.

**The model.** Alternation is Chandra, Kozen and Stockmeyer, *Alternation*, JACM 28(1),
1981, 114–133. The pushdown case is Ladner, Lipton and Stockmeyer, *Alternating Pushdown
and Stack Automata*, SIAM J. Comput. 13(1), February 1984, 135–155,
doi:10.1137/0213010 (earlier as *Alternating Pushdown Automata (Preliminary Report)*, FOCS
1978, 92–106). Both use the state-partitioned presentation.

**Fixed-machine, language-level statement.** Ladner, Lipton and Stockmeyer prove that the
languages accepted by one-way alternating pushdown automata are exactly the EXPTIME
languages: a language is accepted by *some* one-way APDA iff it is decidable in time
`2^(n^O(1))`. This quantifies over machines on the outside and says nothing about any
single decision problem. The same paper treats stack automata and multi-head variants,
which characterize higher classes — a reason not to transfer the statement to a device
other than the one it is about.

**Uniform statement.** A different statement is that the *uniform acceptance problem* —
given an alternating pushdown automaton `M` and a word `w`, does `M` accept `w`? — is an
EXPTIME-complete decision problem about pairs `(M, w)`. The language-level characterization
and the uniform completeness statement are **not the same claim**, neither follows from the
other by inspection, and a bridge must pick one and prove it. Other EXPTIME-complete
problems in the neighbourhood — alternating reachability in pushdown systems, emptiness
for alternating pushdown devices — are again different problems about different objects,
and are not interchangeable with full-input one-way APDA acceptance.

**A first step, now built.** [Alternating pushdown systems](alternating-pushdown-systems.md)
defines the standard input-free single-symbol-pop model and proves, in both directions, that
full-input acceptance of **one fixed word** by a machine in the pop-one class is
reachability in a compiled system, with the head position baked into the control. That
removes the input from the question. It proves no cost, no polynomial-time bound and no
complexity-class statement, and it names the normalizations it does not do.

**What a bridge here would still have to do.** Even the language-level statement is about
the state-partitioned model with its vacuous-dead-end convention, so relating it to this
formalization needs, in order: the state-partitioned presentation defined; a proved
simulation between it and the group presentation here; and only then a simulation against
`EXPTIME` as defined in
[`Complexity.Defs`](../../../Silmaril/Computability/Complexity/Defs.lean), in two separate
directions (a clocked TM2 program simulating an APDA, and an APDA simulating an
exponential-time program). Each of those is an obligation in its own right.

## Conjunctive and alternating grammars

On the grammar side the literature offers two different formalisms, and the difference
matters. *Alternating context-free grammars* (Moriya, *A grammatical characterization of
alternating pushdown automata*, Theoretical Computer Science 67(1), 1989, 75–85,
doi:10.1016/0304-3975(89)90023-6) characterize alternating pushdown automata.
*Conjunctive grammars* (Okhotin, *Conjunctive grammars*, Journal of Automata, Languages
and Combinatorics, 2001) are the synchronized variant: Aizikowitz and Kaminski
(*Conjunctive Grammars and Alternating Pushdown Automata*, WoLLIC 2008, LNCS 5110, 44–55,
doi:10.1007/978-3-540-69937-8_6; journal version Acta Informatica 50(3), 2013, 175–197)
show they correspond to *synchronized* alternating pushdown automata, a more restricted
device. So conjunctive grammars are **not** a grammar form of the arbitrary alternating
automaton here, and the library makes no such identification. Positive conjunctive grammars
are now defined, in [Conjunctive grammars](conjunctive-grammar.md), with no theorem
relating them to this topic; alternating context-free grammars are not defined.

## What is not proved

- **No equivalence of presentations.** The state-partitioned model is not defined and no
  simulation relates it to the group form here. The two differ at universal dead ends.
- **No complexity statement.** No connection to `Silmaril.Computability.Complexity`, no
  EXPTIME claim, in either the fixed-machine or the uniform reading.
- **No grammar correspondence.** Nothing equates these automata with conjunctive
  grammars, alternating context-free grammars, or any synchronized fragment of either.
- **No closure properties and no complement.** The `both` example branches universally in
  a way that reads like an intersection, but no closure of the accepted languages under
  intersection, union or complement is proved, and no language of an alternating machine
  that genuinely uses alternation is characterized. `Examples` characterizes only
  `nestedApda`, whose alternation is unused.
- **No equivalence of acceptance conditions.** As in the base topic, empty-stack and
  final-state acceptance are not proved to coincide.
- **No rejection procedure.** The tree characterization bounds nothing, so it decides
  nothing; each rejection in `Examples` is a proof about one configuration, not a decision
  for a word.
- The computations in `Examples` are checks on fixed words, trees and configurations.
