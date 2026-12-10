# The decision bridge: a fixed word, an alternating pushdown automaton, a decision

This topic closes the chain built in the three previous slices:

[alternating pushdown automaton](pushdown-alternating.md) →
[alternating pushdown system](alternating-pushdown-systems.md) →
[saturation](apds-saturation.md) → a `Bool`.

The reduction turns full-input acceptance of **one fixed word** into a reachability query;
this topic compiles that query's target set into a target automaton, discharges every
hypothesis the solver needs, and states an `iff` between a computation and
`Alternating.Machine.AcceptsWith`.

[`Bridge.Defs`](../../../Silmaril/Computability/Pds/Bridge/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Bridge/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Bridge/Examples.lean)

## Why the solver had to be relativized first

The reduction's target set is

```
target m w accept c = accept ⟨c.location.1, w.drop c.location.2, c.stack⟩
                        ∨ (⟨c.location.1, []⟩ ∈ m.universal)
```

and it is **unbounded in the control locations**. The first disjunct holds at *every*
position above `w.length`, because `w.drop i = []` there; and the empty universal group
disjunct holds at every position and every stack, since it constrains neither. No automaton
built from finite data denotes that set globally, so the global form of
[the solver's](apds-saturation.md) correctness cannot be applied.

The solver is therefore relativized, in
[`Saturation.Thms`](../../../Silmaril/Computability/Pds/Saturation/Thms.lean): the `_dom`
variants of soundness, completeness and the decision procedure ask the denotation
hypotheses only at the roots the construction can look at, named by a predicate `Dom` on
states. The relativization is **free** here, because `Dom` is instantiated as *membership in
`solverStates m w`* — the very list the solver's covering hypotheses already range over, so
nothing beyond those hypotheses is assumed. The relativized soundness proof needs no change
beyond the base case: `Interp` and local validity are untouched, only
`edgeValid_base`/`interp_final_base` consult the denotation, and only at an edge source or a
final state.

`solverStates m w` is the auxiliary accept-all state together with every root pairing a
control state of `m.controlStates` with a position `≤ w.length`;
`mem_solverStates_inl_iff` is that characterization, and the reduction's rules provably stay
inside it (`rule_source_mem_solverStates`, `rule_target_mem_solverStates`, using the
reduction's own `position_le_of_mem_rules`).

## The target automaton

`targetAutomatonOf letters nilRoots anyRoots` has one auxiliary state, `Sum.inr ()`, the
**accept-all** state: an edge `⊤ --γ--> {⊤}` for each `γ ∈ letters` and `⊤` final, so it
accepts every word over `letters` (`accepts_inr`). Then

* a root in `nilRoots` is final with no outgoing edge, so it accepts exactly the empty
  stack;
* a root in `anyRoots` is final with an edge `--γ--> {⊤}` per letter, so it accepts every
  stack.

`accepts_inl_iff` is the exact denotation at a root:

```
Accepts (Sum.inl r) β ↔ (r ∈ nilRoots ∧ β = []) ∨ r ∈ anyRoots
```

Every obligation is `Sum.inr ()`, so `noRootTargets_targetAutomatonOf` holds **by
construction** — the automaton has no edge into a control root, which is the standard
requirement and what soundness needs. The edge list is `dedup`ed, so
`edges_nodup_targetAutomatonOf` is free, and `edges_mem_candidateEdges` puts every edge in
the candidate universe because `canon`-free obligation sets of the form `[Sum.inr ()]` are
singleton sublists of `solverStates`.

**The letters must cover the stack alphabet** (`∀ γ, γ ∈ letters`). The accept-all state can
only accept words over the letters it has edges for, while the target set puts no
restriction on the stack, so without covering the denotation would fail on a stack holding
an uncovered symbol. This is the finite-alphabet restriction the bridge is stated under,
and it is the usual one — a pushdown automaton has a finite stack alphabet. The bridge is
also stated for `Type`-valued state, input and stack types, because the solver puts the
control locations and the auxiliary states in one universe.

## The three full-input acceptance modes

All three are the same pair of root lists with different contents. In every case the
**empty universal group** disjunct contributes `vacuousRoots` — every in-scope root whose
control state carries an empty group — and those roots accept *any* stack, because that
disjunct constrains neither the position nor the stack.

| mode | `nilRoots` | `anyRoots` |
| --- | --- | --- |
| `Config.EmptyStack` | `endRoots`: every control state at position `w.length` | `vacuousRoots` |
| `Config.FinalState F` | none | `endRootsIn F` and `vacuousRoots` |
| `Config.FinalStateEmptyStack F` | `endRootsIn F` | `vacuousRoots` |

`char_emptyStack`, `char_finalState` and `char_finalStateEmptyStack` prove the exact
denotation of `target` at every in-scope root, each turning `w.drop i = []` into `i =
w.length` using `i ≤ w.length` from `Dom`. That step is exactly where the relativization
earns its place.

## The decision

`decideEmptyStack`, `decideFinalState` and `decideFinalStateEmptyStack` saturate the
compiled system against the mode's target automaton and run the Boolean acceptance check at
`(m.start, 0)` with the machine's initial stack. The correctness theorems, under
`PopsOne m` and a covering letter list:

```
theorem acceptsWith_iff_decideEmptyStack (hpop : PopsOne m) (hletters : ∀ γ : Γ, γ ∈ letters)
    (hstable : Stable m w (targetEmptyStack m w letters) n) :
    decideEmptyStack m w letters n = true ↔ m.AcceptsWith Config.EmptyStack w
```

and likewise for the other two modes, with `acceptsWith_iff_decideAccepts_of_stable` the
generic statement they instantiate.

`Stable m w A₀ n` says one further saturation round adds nothing. It is an `abbrev` over a
bounded `∀`, hence decidable, so `decide` discharges it for a concrete machine. The
alternative `acceptsWith_iff_decideAccepts_of_bound` takes the round bound of
`Saturation.satClosed_saturate_of_le` instead and needs no witness — but that bound is
astronomically large (`|states| · |letters| · 2 ^ |states|` *rounds*), so only the stability
form can actually be run.

## Examples

[`Examples`](../../../Silmaril/Computability/Pds/Bridge/Examples.lean) decides two pop-one
machines over a one-symbol stack alphabet:

- `both` branches universally at `start` into two branches that each read the word and may
  then drain the stack. Checked by computation: `a` is accepted in all three modes, `b` is
  rejected by empty stack (nothing reads it), and `a` is rejected under final state `start`
  (the branches never return there).
- `vacuous` can step into a state carrying an **empty universal group**.
  `vacuous_accepts_b` checks that it accepts `b` by empty stack even though `b` is read by
  nothing and the stack is never emptied — the empty group is the one vacuous acceptance in
  the model and it constrains neither the remaining input nor the stack. The decision
  procedure agrees, through the `vacuousRoots` part of the compiled automaton. This is the
  sharpest check that the empty-group disjunct is compiled faithfully rather than dropped.

## Two solvers, one `iff`

`decideAccepts` above is the **specification**: `Saturation.saturate` for a fixed round
count, then `Saturation.acceptsCheck`. `decideAcceptsFast` is what runs, through
[the fast solver](pds-fast-solver.md): the optimized round of
[the obligation-set dynamic program](pds-obligation-table.md), iterated with an **early
stop**, and acceptance evaluated as one Boolean per state per stack suffix instead of a
recursion into every obligation.

`Thms` proves the same `iff` with `Alternating.Machine.AcceptsWith` for both, in all three
modes (`acceptsWith_iff_decideEmptyStackFast` and the other two), plus a form at a fuel the
loop provably never exhausts that takes no stability witness
(`acceptsWith_iff_decideAcceptsFast_of_fuel`), plus
`decideAcceptsFast_eq_decideAccepts`: wherever both stability checks hold the two decisions
are the same Boolean. The hypotheses are unchanged — the covering invariants the optimized
rounds and the tabulated check need are **proved**, and the relativization predicate is
again membership in `solverStates m w`. `Examples` decides every machine on the optimized
path.

## No runtime claim

Nothing here is a cost model, and neither decision may be read as an exponential algorithm.
The two enumerations are gone from the executable path — mechanically checked, see
[the fast solver](pds-fast-solver.md) — and the path's charge is bounded, in
[the charged cost model](pds-charged-cost.md), by a fixed power of a size parameter times a
single exponential in the number of solver states times the atom-comparison charge. That is
still **not** a complexity statement: no machine is charged, no bit-level encoding is fixed,
and the compilation of a machine and a word into the system and the target automaton is not
itself charged. **No EXPTIME membership is claimed here.**

## What remains for an EXPTIME statement

- `PopsOne` is still a restriction on the machine: the pop-length and bottom-marker
  normalizations named in [the reduction](alternating-pushdown-systems.md) are not built, so
  generalized multi-symbol pops are outside the bridge.
- A cost accounting for the fast solver: the round scan, the canonicalizations, the
  final-membership dynamic program and the loop's iterations, none of which is charged.
- An encoding of machines, words and systems with a size measure, and a simulation by a
  charged machine, relating any of this to `Silmaril.Computability.Complexity`.
- The state-partitioned presentation and its simulation against the grouped model, which
  [the alternating topic](pushdown-alternating.md) still lists, since the EXPTIME literature
  is about that presentation.

## Kept separate

Conjunctive grammars and the synchronized correspondence stay in
[conjunctive grammars](conjunctive-grammar.md), and the pushdown-to-grammar reverse in
[the pushdown topic](pushdown.md). Nothing here touches either.
