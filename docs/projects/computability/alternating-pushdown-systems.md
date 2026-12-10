# Alternating pushdown systems, and acceptance as reachability

An *alternating pushdown system* is the input-free, single-symbol-pop device that
alternating reachability analysis is stated for: a finite set of rules
`⟨p, γ⟩ ↪ {⟨p₁, w₁⟩, …, ⟨pₙ, wₙ⟩}`, each replacing the stack top `γ` by every one of the
words `wᵢ` *at once* and branching universally into the `n` successors. The existential
choice is which rule to use. The model is Bouajjani, Esparza and Maler (*Reachability
Analysis of Pushdown Automata: Application to Model-Checking*, CONCUR 1997, LNCS 1243,
135–150), in the alternating form also used by Cachat (*Symbolic Strategy Synthesis for
Games on Pushdown Graphs*, ICALP 2002).

[`Pds.Defs`](../../../Silmaril/Computability/Pds/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Examples.lean)

This topic does two things: it defines that model, and it compiles an
[alternating pushdown automaton](pushdown-alternating.md) **together with one fixed word**
into one, proving the correspondence in both directions.

## Reachability

`System.Reaches s target c` is the relation written `c ⟹ C` in the literature, with
`target` the set `C`: a **finite** AND-tree rooted at `c`, each internal node applying one
rule and branching into all of that rule's targets, each leaf lying in `C`. It is an
inductive predicate, so it is the least such relation and an infinite computation reaches
nothing.

The literature's `c ⟹ C` fixes the leaf set exactly and then asks for `C' ⊆ C`;
`Reaches s target c` is that query form, `∃ C' ⊆ C, c ⟹ C'`. `System.Reaches.mono` is the
monotonicity in the target that makes the two readings interchangeable for queries.

Two conventions match [the automaton](pushdown-alternating.md) exactly, which is why the
reduction below preserves acceptance rather than approximating it:

- `System.reaches_of_targets_nil` — a rule with **no** targets reaches outright. This is
  the rule `⟨p, γ⟩ ↪ ∅`, for which `⟨p, γv⟩ ⟹ ∅ ⊆ C`, and it is the only vacuous
  reachability in the model.
- `System.not_reaches_of_deadEnd` — a configuration outside the target set at which no rule
  is **enabled** reaches nothing; and `not_usable_of_target_stuck` says a rule one of whose
  targets reaches nothing is useless rather than vacuously satisfied.

One further fact drives a design decision below: `System.reaches_iff_target_of_stack_nil`
proves that **nothing can be done on an empty stack**, because every rule pops a symbol. An
empty-stacked configuration reaches the target set exactly when it is already in it.

## The reduction: a fixed word, eliminated into the control

`ofMachine m w` compiles the automaton `m` and the word `w`. A location is a pair `(q, i)`
of a machine state and the number of letters read:

- an existential transition `t` becomes, at each position `i`, the rule
  `⟨(t.source, i), γ⟩ ↪ {⟨(t.target, i'), t.push⟩}` where `t.pop = [γ]` and `i'` is `i` for
  an ε-move and `i + 1` for a read;
- it is kept at position `i` only when it can read there (`readsAt`): an ε-move always can,
  and a transition reading `a` only where `w[i]? = some a`;
- a universal group becomes one rule whose targets are its members, kept only where the
  group is usable — it has a member, every member leaves the group's own source, every
  member pops the same single symbol, and every member can read there (`groupUsable`).

**No rule carries a read label**; the input is gone. The correspondence, in
[`Thms`](../../../Silmaril/Computability/Pds/Thms.lean), is an iff:

```
theorem reaches_iff_accepts (hpop : PopsOne m) (hi : i ≤ w.length) :
    (ofMachine m w).Reaches (target m w accept) (configAt q i stack) ↔
      m.Accepts accept ⟨q, w.drop i, stack⟩
```

for every position in range, every stack and every final condition, with
`reaches_iff_acceptsWith` the headline instance at the initial configuration. Both
directions are proved: `reaches_of_accepts` turns an acceptance proof tree into an AND-tree
of the system, matching leaves to target membership, existential nodes to singleton rules
and universal nodes to group rules; `accepts_of_reaches` inverts the construction
(`mem_rules_iff`, `of_existRule?_eq_some`, `of_groupRule?_eq_some`) and rebuilds the
automaton's step from each rule.

### Where each convention goes

- **Full input.** `target` is the automaton's final condition read at the configuration a
  location and stack denote. `position_of_target_of_read` proves that when the final
  condition requires the whole word read — as every final condition built from `Config.Read`
  does — a target configuration that is not a vacuous acceptance sits at a position at least
  `w.length`. So every branch of a reaching tree has read the word to its end.
- **Dead ends.** They are dead ends on both sides. A transition that cannot read at a
  position contributes no rule there; a group with a member that cannot read, or whose
  members disagree on the popped symbol or the source, contributes no rule — exactly the
  conditions under which the group is unusable in the automaton.
- **Empty universal groups.** A group with no members accepts in the automaton *whatever
  the stack*, including the empty stack, while every rule of an alternating pushdown system
  pops a symbol. So an empty group **cannot** be a rule here. It is carried by the *target
  set* instead: `target` has the disjunct
  `⟨c.location.1, []⟩ ∈ m.universal` (`target_iff`), which puts every configuration at an
  empty group's source into the set the query asks to reach.
  `System.reaches_iff_target_of_stack_nil` is the fact that forces this, and it is the one
  place where the two models genuinely differ in shape rather than in notation.

### Position and size bounds

- `position_le_of_mem_rules`: **every position the rules mention is at most `w.length`**, so
  the control uses at most `w.length + 1` positions. A reading transition survives only
  where the word has that letter, and there is no such position at `w.length`, so no rule
  can step past the end.
- `length_rules_le`: `(ofMachine m w).rules.length ≤ (w.length + 1) * (|existential| +
  |universal|)` — at most one rule per transition or group and per position.
- `length_targets_of_mem_rules`: each rule branches into one target, or into one per member
  of the group it came from.

`Examples` checks these on a concrete machine by computation: the compiled system for the
word `a a` has exactly seven rules, and no rule mentions a position above `2`.

**These count rules. They are not a cost model.** Nothing here bounds the time to build the
system or to answer the query, and nothing here claims the reduction is computable in
polynomial time.

## What is not claimed

- **No polynomial-time reduction.** The size bounds above are counts of syntax. No
  statement in the topic is about time, and `ofMachine` is not analysed as an algorithm.
- **No EXPTIME membership and no completeness.** There is no solver, no saturation
  algorithm, no bound on the cost of deciding `Reaches`, and no statement relating anything
  here to `Silmaril.Computability.Complexity`. The reduction moves a question from one model
  to another; it does not answer it.
- **No decision procedure for `Reaches` at all.** `Reaches` is a least fixed point with no
  bound attached, so nothing here decides it, in either direction.

## What normalization remains

The reduction is stated for machines all of whose transitions pop exactly one stack symbol
(`PopsOne`), the classical pushdown transition shape and the shape an alternating pushdown
system rule has. It is a restriction on the input, **not** a claim that the generalized pop
of [the automaton](pushdown-alternating.md) can be normalized away. To cover every
generalized machine, two further constructions are needed, neither of which is built here:

1. **Pop-length normalization.** A transition popping `γ₁ … γ_k` with `k ≥ 2` has to become
   a chain of single-symbol pops through fresh locations that record which transition is
   being executed and how much of its `pop` has been consumed — `(q, t, j)` for `j < k`.
   Because `pop` is fixed data of the transition, those locations need not remember the
   symbols themselves: at `(q, t, j)` only the symbol `t.pop[j]` has a rule, so a stack that
   does not match dead-ends, which is the behaviour wanted. The step is no longer atomic,
   so the argument that a partially popped branch rejects has to be made rather than
   assumed.
2. **Empty pop and a bottom marker.** A transition with `pop = []` pushes without
   consuming and applies to the empty stack, which no single-symbol-pop rule can do. The
   standard fix is a fresh bottom symbol that is never popped, with `pop = []` represented
   as "pop `γ`, push `ψγ`" for each `γ` in the machine's stack alphabet together with the
   marker. That changes the initial configuration and the target set, so the correspondence
   has to be re-proved across the marker.

Until those exist, the reduction here covers the pop-one class only, and the alternating
automaton's generalized transitions are outside it. `Examples.popsOne_both` shows what a
machine in the class looks like; the `both` machine of
[the alternating topic](pushdown-alternating.md) is *not* in it, because its ε-moves pop
nothing.

## Where this goes: a verified saturation upper bound

The reason to land in this model is that alternating pushdown-system reachability has a
*saturation* algorithm: Bouajjani–Esparza–Maler compute, for a regular target set given as
an automaton over the stack alphabet, the set of configurations that reach it, by saturating
that automaton with new transitions until closure — and the alternating case produces an
alternating automaton over the stack alphabet. A first layer of that algorithm now exists,
in [Saturation](apds-saturation.md): the alternating word automaton with its semantics and
prefix composition, an executable saturation round with proved edge and round bounds, and
**both** correctness directions and the executable reachability decision procedure they
give. The compilation of this topic's `target` predicate into a P-automaton is now built too, in
[the decision bridge](apda-decision-bridge.md), for all three full-input acceptance modes —
so full-input acceptance of a supplied word by a `PopsOne` machine is **decided** by a
computation. A quotable complexity bound would still need a costed implementation of the
saturation round and its enumerations, an encoding with a size measure and a charged machine
semantics, so the complexity statements recorded in
[the alternating topic](pushdown-alternating.md) remain unproved and unrelated to anything
here.

## Kept separate, deliberately

- The **conjunctive and synchronized correspondence** — conjunctive grammars against
  synchronized alternating pushdown automata — stays in
  [conjunctive grammars](conjunctive-grammar.md) as pending work. Nothing in this topic
  relates grammars to systems.
- The **pushdown-to-grammar reverse** (every language accepted by a pushdown automaton is
  context-free, by the triple construction) stays pending in
  [the pushdown topic](pushdown.md).
- The **state-partitioned alternating automaton** and its simulation against the grouped
  model stay pending in [the alternating topic](pushdown-alternating.md). The reduction here
  is about the grouped model, so it inherits that gap: it says nothing about the
  presentation the EXPTIME literature uses.
