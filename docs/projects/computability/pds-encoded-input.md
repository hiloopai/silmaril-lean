# The solver's query on finite encoded input

[The charged cost model](pds-charged-cost.md) bounds the solver's charge by a `size`
parameter and leaves the atom-comparison charge `cmp` open. Both are **assumptions about the
input**. This topic removes them: the query is encoded into a fixed finite alphabet, every
size parameter is bounded by the encoded length, the comparison charge is justified from the
encoding, and the charge of the solver core becomes single-exponential in the length of the
input string — with no hypotheses at all.

[`Encode.Defs`](../../../Silmaril/Computability/Pds/Encode/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Encode/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Encode/Examples.lean)

## Four tokens, and why the numbers are unary

```
inductive Tok where | u | s | l | r
```

A unary tick, a number terminator, and the two tags of a sum. Every number — every state
index, every letter index, and **every list length** — is written in unary, so
`(encNat n).length = n + 1`.

That is the point. With binary counts a short string could declare exponentially many
ambient states, and then a bound that is "single exponential in the number of states" would
say nothing about the input length. Here the ambient states are **enumerated explicitly**
and every count is paid for in tokens, so `Thms.size_le_length` gives

```
q.size ≤ (encQuery q).length
```

and likewise `states_length_le_length`, `letters_length_le_length`.

## The format, and that it is unambiguous

Each list is length-prefixed in unary and then its elements are concatenated. That is what
lets every decoder recurse **structurally** — on the token list for a number, on the
prefixed count for a list — so there is no well-founded recursion anywhere. The decoders are
`Option`-valued and the top one consumes the whole string. Two theorems:

```
theorem decQuery_encQuery (q : Query) : decQuery (encQuery q) = some q
theorem decQuery_sound (ts) (q) (h : decQuery ts = some q) : ts = encQuery q
```

The second is the one that matters for the bound: a string the decoder accepts **is** the
encoding of what it returns, so the length of an accepted string is the encoded length of
its query, and the encoder is injective (`encQuery_injective`).

## Validity, checked in a scan

`Query.wellFormed` is the decidable form of the structural hypotheses the charged bound
needs: the edge list deduplicated, every edge drawn from the declared states and letters,
every rule's source and popped symbol declared. The candidate-edge hypothesis is **not**
checked by enumerating `candidateEdges` — that universe is exponential — but by requiring
each edge's obligation list to be **already canonical**, which implies it is a sublist of the
state list, which is what `Saturation.mem_candidateEdges` wants. Every check is a scan.

`wellFormed_nodup`, `wellFormed_cand`, `wellFormed_source` and `wellFormed_pop` discharge
exactly the four hypotheses of
[the charged bound](pds-charged-cost.md); the fifth (`letters.length ≤ size`) is free,
because `size` has `|letters|` as a summand.

## Invalid strings

`decQuery` answers `none` on a string that is not an encoding, and `decideEncoded` is total:

```
theorem decideEncoded_eq_false_of_none (h : decQuery ts = none) : decideEncoded ts = false
theorem decideEncoded_eq_false_of_not_wellFormed (h : decQuery ts = some q)
    (hwf : q.wellFormed = false) : decideEncoded ts = false
theorem encodedCharge_eq_zero_of_none (h : decQuery ts = none) : encodedCharge cmp ts = 0
```

**This is a convention, stated as such.** "Not an encoding, therefore not in the language"
is how the decision problem is set up here; it is not a claim that any language is hard, nor
that the strings accepted characterize alternating pushdown acceptance. On a well-formed
encoding the answer is the fast solver's own decision
(`decideEncodedWith_encQuery`); turning that into a *reachability* statement is
`Solver.reaches_iff_acceptsCheckDp_fix_dom`, under **its** denotation hypotheses, which this
format does not check — the target automaton in a query is arbitrary.

## The charge, in the encoded length

The solver is run at `Solver.fixFuel`, the fuel the early-stop loop provably never exhausts,
computed from the decoded query — so the fuel is not an input field that could be inflated.
`fuel_le` bounds it by `2 ^ (3n) + 1`, and then

```
theorem encodedCharge_le (cmp) (ts) :
    encodedCharge cmp ts ≤ 2 ^ (188 * ts.length + 188) * (cmp + 1)
```

for **every** string, with no hypotheses: an invalid one costs nothing, a valid one at most
that. The constant 188 comes from the exponent 47 of
[the charged model](pds-charged-cost.md) and is not optimized.

### The comparison charge, justified

An index in the input is written in unary, so its value is at most the input length, and
comparing two of them by scanning costs at most that. Charging `cmp := |ts|`:

```
theorem encodedCharge_indexCharge_le (ts) :
    encodedCharge ts.length ts ≤ 2 ^ (189 * ts.length + 189)
```

A bound on the charge of the solver core as a function of the input length alone. (A
bit-level machine would compare two indices in `O(log n)` instead; charging the full unary
length is the pessimistic, defensible choice here, and `cmp := 1` is the finite-index
reading, also covered since the bound is stated for every `cmp`.)

### What is charged and what is not

Charged: the solver core, exactly as in [the charged model](pds-charged-cost.md) — rounds,
canonicalizations, dedup and union, the fixed-point tests, the loop, the final Boolean suffix
tables, the table lookups and scans.

**Not charged in this topic:** the decoder. `decQuery` and `Query.wellFormed` run
uncharged in `decideEncoded`, so `encodedCharge` is the charge of the *core*. They are
charged, with polynomial bounds in the token length on every input, in
[the encoded checker](pds-encoded-checker.md), which also strengthens the validation until
the accepted strings are a reachability language.

## The bound has the shape of this repository's exponential clock

`Silmaril.Computability.PolynomialClock.exponentialBudget` is `2 ^ (c · (n + 1) ^ d)`, which
at the linear clock `⟨c, 1⟩` is exactly `2 ^ (c · n + c)`. So

```
theorem encodedCharge_le_exponentialBudget (cmp) (ts) :
    encodedCharge cmp ts ≤ PolynomialClock.exponentialBudget chargeClock ts.length * (cmp + 1)
theorem encodedCharge_indexCharge_le_exponentialBudget (ts) :
    encodedCharge ts.length ts ≤ PolynomialClock.exponentialBudget indexChargeClock ts.length
```

with `chargeClock = ⟨188, 1⟩` and `indexChargeClock = ⟨189, 1⟩`. **These are arithmetic
identities.** They say the charge fits the budget shape `ClockKind.exponential` uses; they do
not produce a machine, and they are not `Complexity.EXPTIME` statements.

## The front end, as far as it goes

For a fixed machine, the compiled instance's state count is linear in the word length:

```
theorem length_solverStates (m) (w) :
    (Bridge.solverStates m w).length = 1 + m.controlStates.length * (w.length + 1)
```

**The outstanding front-end lemma** is the syntax size of the compiled system:

> for a fixed pop-one machine `m`, `Cost.systemSize (Pds.ofMachine m w) ≤ p(|w|)` for a
> polynomial `p` depending only on `m`.

The reduction already exposes the rule count (`Pds.length_rules_le`:
`≤ (|w| + 1) · (|existential| + |universal|)`) and the per-rule target count
(`Pds.length_targets_of_mem_rules`). What is missing is a bound on each compiled target's
**replacement word** by the longest `push` among the machine's transitions; with it,
`systemSize` follows by summing, and the same for `automatonSize` of the compiled target
automaton (whose edges are one per letter per `anyRoots` root, deduplicated).

**Syntax size is not compilation time.** Even with that lemma, `ofMachine` and
`targetAutomatonOf` are *uncharged* here and in [the charged model](pds-charged-cost.md):
a polynomial bound on the size of the compiled instance says nothing about the cost of
building it.

## Survey: what a later charged machine simulation would reuse

For the next step — relating a charge to an actual machine — this repository already has:

| piece | where | what it gives |
| --- | --- | --- |
| `Complexity.Language := Nat → Prop` | `Silmaril/Computability/Complexity/Defs.lean` | languages are predicates on `Nat`, **not** on strings |
| `InputEncoding` with `binary` (`Nat.bits`) and `unary`, and `InputEncoding.size` | `Silmaril/Computability/UniformHaltingClock/Defs.lean` | the only input measure the classes use |
| `Program` (a Mathlib `Turing.FinTM2` plus `inputSymbol : Bool ≃ tm.Γ tm.k₀` and an `answer` map), `Program.Returns` | same | the machine model and its step count |
| `PolynomialClock`, `PolynomialClock.exponentialBudget`, `ClockKind.exponential` | `Silmaril/Computability/MeasuredFamily/Defs.lean` | the budget shape the bounds above already match |
| `HasTimeDecider`, and `EXPTIME encoding language := HasTimeDecider .exponential encoding language` | `Complexity/Defs.lean` | what a membership claim would have to produce |
| `FuelSimulation`, `Initialization`, `PolynomialTally`, `ExponentialTally` (`ClockCompiler .exponential`) | `Silmaril/Computability/UniformHaltingClock/…` | fuel-fed simulation and deadline construction, already built |
| `MeasuredFamily.PolynomiallyBounded.transport` | `Silmaril/Computability/MeasuredFamily/Thms.lean` | the generic resource-preserving-simulation lemma, stated for `HaltCost` |

and it is missing, concretely:

1. **No `Charged`-to-machine bridge.** Nothing maps a `Cost.Charged` charge to
   `Program.Returns` steps or to `StepMachine.FirstHalt`. There is no "compile a Lean
   function into a `Program`" construction anywhere, by design — `complexity-classes.md`
   states the API deliberately admits no uncharged host-language evaluator.
2. **No alphabet adapter.** `Program` takes its input through `Bool ≃ tm.Γ tm.k₀` and
   `Language` is a predicate on `Nat`, while this topic's strings are `List Tok` over four
   symbols. A `Tok`-to-`Bool` widening (two bits per token, so lengths change by a factor of
   two) plus a `List Bool`-to-`Nat` reading, or a `List Tok`-valued language notion, does not
   exist.
3. **No charged decoder** — now supplied by [the encoded checker](pds-encoded-checker.md),
   which leaves the fuel arithmetic as the remaining uncharged operation.
4. The front-end lemma above, and `PopsOne` with the pop-length and bottom-marker
   normalizations of [the reduction](alternating-pushdown-systems.md).

## No complexity-class claim

**No `Complexity.EXPTIME` membership is claimed here, and none follows.** What is proved is
a bound on a charge — of an instrumented evaluator whose value is the fast solver's
decision — as a function of the length of an encoded input string. The four items above are
what stand between that and a class membership, and the second and third are not
formalities: a factor-two alphabet change and an uncharged decoder both have to be accounted
for, and the machine simulation has to charge each list cell the solver touches.

## Kept separate

Classical and generalized APDA normalization stays in
[the alternating topic](pushdown-alternating.md) and
[the reduction](alternating-pushdown-systems.md); conjunctive grammars and the synchronized
correspondence stay in [conjunctive grammars](conjunctive-grammar.md), and the
pushdown-to-grammar reverse in [the pushdown topic](pushdown.md). Nothing here touches any
of them.
