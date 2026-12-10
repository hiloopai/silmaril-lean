# The fast solver: the optimized round, wired in end to end

[The obligation-set dynamic program](pds-obligation-table.md) replaced the obligation-set
enumeration and proved its optimized saturation round equivalent to the original — but the
solver and [the decision bridge](apda-decision-bridge.md) still ran the old enumeration.
This topic switches them over, and removes the second enumeration in the pipeline: the
acceptance check.

[`Solver.Defs`](../../../Silmaril/Computability/Pds/Solver/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Solver/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Solver/Examples.lean) ·
[`Bridge.Thms`](../../../Silmaril/Computability/Pds/Bridge/Thms.lean) ·
[`Bridge.Examples`](../../../Silmaril/Computability/Pds/Bridge/Examples.lean)

## What runs now

| stage | specification (kept) | what runs |
| --- | --- | --- |
| one round | `Saturation.satStep` via `leadSets` + `List.sections` | `Obligation.satStepDp` via the obligation table |
| iteration | `Saturation.saturate`, a fixed round count | `Solver.saturateFix`, **early stop** |
| final membership | `Saturation.acceptsCheck`, a recursion into every obligation | `Solver.acceptsCheckDp`, **one Boolean per state per suffix** |
| the decision | `Bridge.decideAccepts` | `Bridge.decideAcceptsFast` |

The specification side is **kept and still proved**, and every optimized result is proved
against it. The two decisions are proved to be the same Boolean wherever both stability
checks hold (`decideAcceptsFast_eq_decideAccepts`), and the examples check that equality by
computation as well.

## Transfer is up to edge membership

Every statement relating the two solvers is of the form `∀ e, e ∈ … ↔ e ∈ …`. **List order
is not claimed and does not hold**: the optimized round builds its candidate list in a
different order from the original. That is the right notion here, because the whole
development is already phrased by membership — `Saturation.SatClosed` asks for its edge only
up to the membership of its obligation set, and the final-state lists *are* literally equal
(`final_saturateDp`, `final_saturateFix`), which is all the acceptance base case needs.

Two congruence lemmas carry it:

* `leads_congr` — `Automaton.Leads` depends only on edge membership;
* `accepts_congr` — acceptance depends only on edge and final-state membership.

From them, `mem_satStep_congr` (the specification round is membership-congruent) and then

```
theorem mem_saturateDp_iff (hA …) (hsource …) (hpop …) (hroots …) (n) (e) :
    e ∈ (saturateDp states s A n).edges ↔ e ∈ (saturate states s A n).edges
```

which is the **fixed-point transfer**: whatever is proved of `Saturation.saturate` by
membership — closure, the stability check, acceptance — holds of the optimized rounds.

## The covering invariants are proved, not assumed

The obligation-set dynamic program computes `Leads` correctly only when every edge's
obligations lie in the ambient state list, and the tabulated acceptance check answers
correctly only for a state *in* that list. Both are discharged rather than hypothesized:

* `satStepDp_subset_candidateEdges` — the optimized round's candidates are canonical, hence
  sublists of the state list, hence in the same finite candidate universe as the original's;
* `saturateDp_subset_candidateEdges`, `targets_states_saturateDp` — so the invariant is
  preserved by iteration, which is what licenses iterating the optimized round at all;
* in the bridge, the queried state is `Sum.inl (m.start, 0)`, and the relativization
  predicate of [the decision bridge](apda-decision-bridge.md) is membership in
  `solverStates m w` — so the same hypothesis that the solver already needed is also exactly
  what the tabulated check needs. Nothing new is assumed.

[`Solver.Examples`](../../../Silmaril/Computability/Pds/Solver/Examples.lean) also *checks*
that the invariant is not decoration: asked about a state outside the ambient list, the
table has no entry and the check returns `false` even though that state does accept the word.

## The early stop

```
saturateFix states s A 0       = A
saturateFix states s A (n + 1) = let A' := satStepDp states s A
                                 if EdgesCovered A' A then A else saturateFix states s A' n
```

One round per step, computed **once** and reused by the stability test, stopping at the
first round that adds no edge. Two results make it usable:

* `exists_mem_saturateFix_iff` — the output is one of the specification's rounds, up to edge
  membership, at a round number within the fuel. This is what carries soundness: the
  solver's soundness is a statement about automata **reached by rounds** from the input
  automaton, and stability alone would not exclude a spurious edge, so an arbitrary stable
  automaton would not do.
* `satStableDp_saturateFix_fixFuel` — the fuel `fixFuel = |states| · |letters| · 2 ^ |states|
  + 1` is never exhausted: every step that does not stop adds an edge to a deduplicated list
  of candidates, which cannot happen more than the candidate count times. So the correctness
  statement at that fuel takes **no stability witness**
  (`reaches_iff_acceptsCheckDp_fix_dom_of_fixFuel`,
  `acceptsWith_iff_decideAcceptsFast_of_fuel`).

The fuel is astronomically large, and that is not a runtime claim: it bounds the iterations
the loop *may* take, while the loop stops at the first round that adds nothing. For a
concrete machine the stability check `StableFast` is decidable and `decide` discharges it at
a small fuel — the examples use 3, 4 and 6.

## Final membership without a branching tree

`Saturation.acceptsCheck A q (γ :: β)` recurses into every obligation of every matching
edge, each on the same suffix `β`: one query unfolds a tree whose branching is the
obligation sets', and nothing is shared between branches. The replacement is a dynamic
program in the same shape as the obligation table:

```
acceptTable states A []        = states.map fun q => (q, A.final.contains q)
acceptTable states A (γ :: w)  = acceptLayer states A (acceptTable states A w) γ
acceptLayer states A tab γ     = states.map fun q =>
  (q, (edgesFrom A q γ).any fun e => e.targets.all fun t => boolLookup tab t)
```

**One Boolean per state per suffix**, right to left, each layer reading only the previous
one, so every obligation is a lookup and the recursive call occurs once per letter. The
equivalences:

```
theorem acceptsCheckDp_eq_true_iff (hstates …) (w) (q) (hq : q ∈ states) :
    acceptsCheckDp states A q w = true ↔ A.Accepts q w

theorem acceptsCheckDp_eq_acceptsCheck (hstates …) (w) (q) (hq : q ∈ states) :
    acceptsCheckDp states A q w = acceptsCheck A q w
```

## The old enumeration is not on the executable path

Mechanically checked, not argued: the transitive **value** dependencies of
`decideAcceptsFast`, `decideEmptyStackFast`, `decideFinalStateFast`,
`decideFinalStateEmptyStackFast`, `solveFast` and `satStableDp` contain neither
`Saturation.leadSets` nor `List.sections`, and also neither `Saturation.satStep`,
`satCandidates`, `saturate` nor `acceptsCheck`. The specification functions survive only
inside the *statements* of the transfer theorems, which is where they belong.

## Examples

[`Bridge.Examples`](../../../Silmaril/Computability/Pds/Bridge/Examples.lean) keeps every
earlier decision and **re-decides all of them on the optimized path**: `a` accepted by
empty stack, by final state and by both; `b` rejected by empty stack; `a` rejected under
final state `start`; and the vacuous machine, whose empty universal group accepts `b`
outright even though `b` is read by nothing and the stack is never emptied. Each one is the
decision as actually run — `StableFast` is the loop's own test and `decide` discharges it.
The two solvers' Booleans are also checked equal on four of those inputs, and the early stop
is checked: the loop is stable at fuel 3 and more fuel changes nothing.

## No complexity claim

The round and acceptance enumerations are gone from the executable path, and that is **not**
a complexity statement. Nothing here is costed:

- this slice charges nothing at all — the cost recurrence of
  [the obligation table](pds-obligation-table.md) covers one table, not a round scan, not a
  canonicalization, not the acceptance table, and not the loop. A charged model of this
  whole path, with erasure theorems and a proved single-exponential bound, is
  [the charged cost model](pds-charged-cost.md) — which is still **not** a complexity-class
  statement, for the reasons listed there;
- no encoding of machines, words, systems or automata into bits is fixed, and no size
  measure exists;
- nothing connects any of this to `Silmaril.Computability.Complexity` or to a charged
  machine semantics.

**No EXPTIME membership is claimed, and none follows.** The per-round scan, the
canonicalizations and deduplications, the final-membership dynamic program and the loop are
now charged and bounded in [the charged cost model](pds-charged-cost.md). What remains for a
complexity-class statement is what that page lists: a machine that is charged, a bit-level
encoding that `cmp` would come from, and an input measure for the decision problem rather
than for the solver's own input.

## Still open

- `PopsOne` remains a restriction on the machine: the pop-length and bottom-marker
  normalizations of [the reduction](alternating-pushdown-systems.md) are not built.
- The state-partitioned APDA presentation and its simulation against the grouped model,
  which [the alternating topic](pushdown-alternating.md) lists — the EXPTIME literature is
  about that presentation.
- Conjunctive grammars, the synchronized correspondence and the pushdown-to-grammar reverse
  stay in [conjunctive grammars](conjunctive-grammar.md) and
  [the pushdown topic](pushdown.md); nothing here touches them.
