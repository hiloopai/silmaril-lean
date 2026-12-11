# A charged cost model for the optimized solver path

[The fast solver](pds-fast-solver.md) is what runs, and until now nothing said what it
*costs*. [The obligation table](pds-obligation-table.md) charged a defined abstract
operation for one table, with no connection to an execution. This topic replaces that with
an **instrumented evaluator** of the whole merged path, and proves a bound for it.

[`Cost.Defs`](../../../Silmaril/Computability/Pds/Cost/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Cost/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Cost/Examples.lean)

## The model

`Charged α` is a value together with the charge paid to compute it. For every function on
the fast solver's path there is an instrumented counterpart that

* recurses in the **same shape**, including the short cuts (`memC` stops at a hit,
  `allTargetsC` stops at a failure, `eqListC` stops at the first mismatch);
* pays **one unit per list cell visited** and **`cmp` per comparison of two atoms** — two
  states, two letters, or two table keys.

`cmp` is a parameter, and every bound is linear in `cmp + 1`. Comparing two atoms is not
unit cost: a state or a letter has an arbitrary type, so the model leaves the comparison
charge open and says so. `cmp := 1` is the finite-index reading — states and letters
compared as machine words — and every bound specializes to it.

**Nothing is unit cost.** Table lookups, membership scans, obligation-list equality,
canonicalization, deduplication, the pairwise unions of the fold, edge equality, the union
into the edge set, the fixed-point test and the Boolean suffix tables are all charged by
their actual traversals.

## Erasure is what ties it to execution

```
theorem solveAndCheckC_value :
    (solveAndCheckC cmp states s A₀ fuel q stack).value
      = acceptsCheckDp states (saturateFix states s A₀ fuel) q stack

theorem solveAndCheckC_value_decideAcceptsFast :
    (solveAndCheckC cmp (solverStates m w) (ofMachine m w) A₀ fuel
        (Sum.inl (m.start, 0)) m.initialStack).value = decideAcceptsFast m w A₀ fuel
```

Every level has such a theorem — `memC_value`, `canonC_value`, `dedupC_value`,
`joinStepC_value`, `joinAllC_value`, `tableLookupC_value`, `leadTableC_value`,
`satStepDpC_value`, `edgesCoveredC_value`, `saturateFixC_value`, `acceptsCheckDpC_value` —
so the instrumented evaluator is not a separate algorithm that resembles the solver: it
*is* the solver, with a charge attached. The second theorem identifies the value with
[the bridge's](apda-decision-bridge.md) decision on a supplied word.

## What is charged, and what is not

Charged, each as its own instrumented function with its own bound:

| part | instrumented as |
| --- | --- |
| table lookups and scans | `tableLookupC`, `boolLookupC`, `memC`, `memSetsC`, `memEdgesC` |
| canonicalization | `canonC` (one membership scan of the obligation list per ambient state) |
| obligation-list equality, dedup, union | `eqListC`, `dedupC`, `joinStepC`, `unionC`, `eqEdgeC` |
| the fold, with its options' lookups | `joinAllC` (its option evaluator is itself charged) |
| per-rule replacement-word tables | `leadSetsDpC`, rebuilt per target exactly as the solver does |
| candidate edge construction and scanning | `satCandidatesDpListC`, `edgesFromC` |
| the fixed-point test | `allMemEdgesC`, `edgesCoveredC` |
| the loop | `saturateFixC` |
| the final Boolean suffix tables | `acceptBaseListC`, `allTargetsC`, `anyEdgeC`, `acceptLayerListC`, `acceptTableC` |

**Not charged**: compiling a machine and a word into the pushdown system and the target
automaton (`Pds.ofMachine`, `Bridge.targetAutomatonOf`). The charged path takes the system,
the base automaton, the query stack and the fuel as **inputs**, and the size parameter
measures them.

## The size parameter

```
ruleSize r      = 1 + Σ_{tg ∈ r.targets} (1 + |tg.push|)
systemSize s    = 1 + Σ_{r ∈ s.rules} ruleSize r
automatonSize A = 1 + Σ_{e ∈ A.edges} (1 + |e.targets|) + |A.final|
size            = |states| + |letters| + systemSize s + automatonSize A₀ + |stack|
budget          = size + 2 ^ |states| + fuel + 2
```

So the size parameter covers the ambient states and letters, the **whole syntax** of the
system — one per rule, one per target, one per letter of a replacement word — the base
automaton with its obligations and final states, and the query stack. The budget adds the
one exponential the solver's own cardinality bound allows: there are at most `2 ^ |states|`
canonical obligation sets. `size_le_budget`, `pow_le_budget`, `two_le_budget` and
`fuel_le_budget` are the monotonicity facts, and the syntax lemmas
(`rules_length_le_systemSize`, `targets_length_le_ruleSize`, `push_length_le_ruleSize`,
`edge_targets_le_automatonSize`, `final_length_le_automatonSize`) discharge every length
hypothesis from the size parameter alone.

## The bounds

Each is `b ^ k · (cmp + 1)` for the budget `b`:

| stage | bound |
| --- | --- |
| one fold step | `b ^ 13 · (cmp + 1)` |
| one suffix table (`leadTableC`) | `b ^ 31 · (cmp + 1)` |
| one replacement word (`leadSetsDpC`) | `b ^ 32 · (cmp + 1)` |
| **one round** (`satStepDpC`) | `b ^ 42 · (cmp + 1)` |
| the whole loop (`saturateFixC`) | `b ^ 46 · (cmp + 1)` |
| final membership (`acceptsCheckDpC`) | `b ^ 18 · (cmp + 1)` |
| **the whole path** (`solveAndCheckC`) | `b ^ 47 · (cmp + 1)` |

and in the size parameter, with no budget in sight:

```
theorem solveAndCheckC_cost_single_exponential :
    (solveAndCheckC cmp states s A₀ fuel q stack).cost
      ≤ (size + fuel + 2) ^ 47 * 2 ^ (47 * (|states| + 1)) * (cmp + 1)
```

**This is the single-exponential statement**: a fixed power of the size parameter and the
fuel, times a single exponential in the number of ambient states, times the atom-comparison
charge. `decideAcceptsFast_charge` is the same bound for the decision of a supplied word,
with [the bridge's](apda-decision-bridge.md) own hypotheses discharging the covering ones.

Two things to read carefully:

- **The exponent is not optimized.** 47 is what the composition gives with generous
  rounding at each level; the content is that the charge is a *fixed power* of the budget.
- **The loop bound is in the fuel supplied.** It bounds `fuel` rounds; the early stop may
  return much sooner. At the provably sufficient `Solver.fixFuel`, which is
  `|states| · |letters| · 2 ^ |states| + 1`, the bound stays single-exponential, because
  that fuel is itself a polynomial times `2 ^ |states|`.

The invariants the round bound needs are **preserved, not assumed**: along the loop the edge
set stays a nodup list of candidate edges, hence of length at most
`|states| · |letters| · 2 ^ |states| ≤ b ^ 3`, and every obligation list stays no longer
than the state list (`saturateFix_invariants`). That is what carries the induction over the
rounds.

## Computed

[`Examples`](../../../Silmaril/Computability/Pds/Cost/Examples.lean) runs a two-rule system on
a two-symbol stack, all by kernel computation:

- the whole path costs **475** at `cmp := 1`, and its value is the fast solver's decision;
- the pieces: one round **90**, the whole loop **401**, the final membership **74**, and
  `401 + 74 = 475`;
- linearity in the comparison charge: **382** at `cmp := 0`, **661** at `cmp := 3`;
- the size parameter is **13** and the budget **28**, so the proved bound is `28 ^ 47 · 2`,
  about `10 ^ 68`, against an actual charge of 475 — the slack is checked to hold, and it
  is enormous. The bound is an asymptotic shape, not an estimate.

## No complexity-class claim

**No `Complexity.EXPTIME` membership is claimed, and none follows from these theorems.**
What is proved is a bound on a *charge* defined by an instrumented evaluator whose value is
the solver's. Between that and a complexity-class statement there is still:

- **no machine.** Nothing relates `Charged` to `Silmaril.Computability.Complexity`, to the
  clocked TM2 programs of `UniformHaltingClock`, or to any machine semantics. A charge is
  not a running time until a machine is charged for it.
- **no encoding** *in this topic*. `cmp` is a parameter here, not a cost derived from an
  encoding, and nothing in this topic fixes how a system, an automaton or a configuration is
  written down. [The encoded-input topic](pds-encoded-input.md) now supplies a finite
  four-token encoding, bounds every size parameter by the encoded length, and justifies the
  comparison charge from it — but the list cells are still cells rather than words of a
  tape, and no machine is charged for them.
- **no input measure for the decision problem.** The size parameter measures the *solver's*
  input (states, letters, system syntax, base automaton, stack);
  [the encoded-input topic](pds-encoded-input.md) ties that to the length of an input string.
  For a statement about alternating pushdown *acceptance* one still needs the size of the
  machine and word, and the compilation `ofMachine` / `targetAutomatonOf` — which is charged
  nowhere — related to it; that topic states the outstanding front-end lemma exactly.
- `PopsOne`, the pop-length and bottom-marker normalizations of
  [the reduction](alternating-pushdown-systems.md), and the state-partitioned presentation
  of [the alternating topic](pushdown-alternating.md) remain open, so the decision problem
  this path solves is still the restricted one.

## Kept separate

Classical and generalized APDA normalization stays in
[the alternating topic](pushdown-alternating.md) and [the reduction](alternating-pushdown-systems.md);
conjunctive grammars and the synchronized correspondence stay in
[conjunctive grammars](conjunctive-grammar.md), and the pushdown-to-grammar reverse in
[the pushdown topic](pushdown.md). Nothing here touches any of them.
