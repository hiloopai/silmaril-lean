# The encoded checker: charged decoding, strengthened validation, a reachability language

[The encoded input topic](pds-encoded-input.md) bounds the **solver core's** charge by the
encoded length, with the decoder and the validity check running uncharged, and makes no claim
about what the accepted strings mean. This topic closes both gaps: decoding and validation
are charged, and the strengthened validation makes the accepted strings an actual
reachability language.

[`Checker.Defs`](../../../Silmaril/Computability/Pds/Checker/Defs.lean) ·
[`Thms`](../../../Silmaril/Computability/Pds/Checker/Thms.lean) ·
[`Examples`](../../../Silmaril/Computability/Pds/Checker/Examples.lean)

## Charged decoding, polynomial on every input

Every decoder of [the encoded topic](pds-encoded-input.md) has a charged counterpart that
recurses in the same shape and pays **one unit per token examined**, stopping where the
string stops being an encoding. `Thms.decQueryC_value` is the erasure — the value is the
uncharged decoder — and

```
theorem decQueryC_cost (ts : List Tok) : (decQueryC ts).cost ≤ (ts.length + 2) ^ 16
```

holds for **every** input: a success, a long truncated unary prefix, a length field that
overshoots the string, a nested list that runs out of tokens. Two facts make that work:

* **a unary length field is itself unary**, so the count it yields is below the input length
  (`Encode.decNat_sound` gives `n + 1 + |rest| = |ts|`), and a list loop therefore cannot be
  made to run longer than the string;
* **a decoder's remainder is a suffix of its input**, so the lengths bounding the per-step
  charge never grow.

`Thms.decCountC_cost` is the generic loop bound — `(n + 1) · (per-element bound + 1)` — and
`Thms.decListWithC_cost` the length-prefixed list bound, three exponents above its element
decoder's. The exponent 16 at the top is the composition of four nesting levels (states,
letters, rules with targets with replacement words, edges with obligations) and is not
optimized.

## Charged validation, with early rejection

`validCost` charges the scans **and the rebuilding**: each edge's canonical obligation list
is recomputed with `Cost.canonC` and compared with `Cost.eqListC`, each membership test is a
`Cost.memC` scan, and the deduplication of the edge list performs real edge equalities
(`Cost.memEdgesC`). It **stops at the first failing check**, so an invalid query is paid for
only as far as it was examined, and it never enumerates `Saturation.candidateEdges` — that
universe is exponential; the candidate-edge hypothesis comes from canonicality, as before.

```
theorem validCost_le (cmp) (q) : validCost cmp q ≤ (q.size + 2) ^ 15 * (cmp + 1)
theorem decode_validate_poly (cmp) (ts) (hd : decQuery ts = some q) :
    (decQueryC ts).cost + validCost cmp q
      ≤ (ts.length + 2) ^ 16 + (ts.length + 2) ^ 15 * (cmp + 1)
```

The validator's value is `valid` by construction (`Thms.validC_value`), and each charged
check's value is the corresponding conjunct (`Thms.nodupEdgesC_value`,
`Thms.edgeChecksC_value`, `Thms.ruleChecksC_value`), which is what makes the early rejection
the specification's own.

## The accepted strings are a reachability language

`valid` is **strictly stronger** than `Encode.Query.wellFormed`. Besides that one's
conditions it requires

* no edge obligation to be a control root (`Saturation.NoRootTargets`);
* every final state, every rule target's root, and the queried state to be among the
  declared states;
* the queried state to be a control root.

Those are exactly the side conditions the solver's `iff` needs, and the target set is taken
to be the automaton's **own** `Saturation.configSet`, which makes the solver's two denotation
hypotheses hold *by definition* (`fun _ _ _ h => h`). The fuel is `Solver.fixFuel`, which the
early-stop loop provably never exhausts. Hence

```
theorem valid_reach_iff (hv : valid q = true) :
    acceptsCheckDp q.states (saturateFix q.states q.system q.automaton q.fuel)
        q.queryState q.stack = true ↔
      q.system.Reaches (configSet q.automaton) (queryConfig q)

theorem decideEncodedReach_eq_true_iff (ts : List Tok) :
    decideEncodedReach ts = true ↔
      ∃ q : Query, decQuery ts = some q ∧ valid q = true ∧
        q.system.Reaches (configSet q.automaton) (queryConfig q)
```

**The accepted strings are exactly the valid encodings of true reachability instances.**
Malformed strings and invalid queries are rejected, and the solver is not run on them.

### The two semantics are kept apart

`Encode.decideEncoded` is **unchanged**: it checks only the weaker
`Encode.Query.wellFormed` and answers with the solver's Boolean, carrying no reachability
claim. `decideEncodedReach` is a separate definition with the stronger check. That the
difference is real is checked in `Examples`: a query whose single edge has a **control root**
as an obligation passes `wellFormed` and fails `valid`, and is rejected by the checker.

`Thms.valid_wellFormed` records the implication `valid → wellFormed`, which is also what
lets the earlier topic's charge bound for the solver core apply here.

## The whole charge

```
theorem encodedChargeTotal_le (cmp) (ts) :
    encodedChargeTotal cmp ts ≤ 2 ^ (188 * ts.length + 190) * (cmp + 1)
```

For every input string, with no hypotheses: decoding and validation are polynomial, the
solver core is the single exponential, and the sum stays single-exponential in the token
length. With the index-comparison charge of [the encoded topic](pds-encoded-input.md)
(`cmp := |ts|`, a unary index scan) this is still single-exponential in the input length.

### What is still uncharged — explicitly

* **The fuel.** `Query.fuel` is `Solver.fixFuel q.states q.letters`, which multiplies
  `2 ^ |states|`. Constructing that numeral and the arithmetic on it is **not** charged; the
  loop is charged per round, but the number of rounds is handed to it as a `Nat`.
* **The `Cost.Charged` bookkeeping**: the additions that accumulate charges, the structure
  allocations, the `Query` projections.
* **Compiling a machine and a word** into the system and the target automaton
  (`Pds.ofMachine`, `Bridge.targetAutomatonOf`), as before: the charged path takes them as
  inputs. The outstanding front-end lemma is stated in
  [the encoded topic](pds-encoded-input.md).

## Computed

[`Examples`](../../../Silmaril/Computability/Pds/Checker/Examples.lean), all by kernel
computation on a two-state instance:

- the encoding is 25 tokens; decoding costs **39**, validating **17**, the solver core
  **67** — **123** in total at `cmp := 1`;
- the instance is accepted, and `q0_reaches` extracts the *reachability statement* from that
  computation through the `iff`;
- the control-root edge passes `wellFormed`, fails `valid`, is rejected, and costs **70** —
  decoder plus validator, no solver;
- a 40-token run of unary ticks with no terminator is rejected at a charge of **41**: one
  scan, linear in the string, no blow-up;
- the empty string is rejected.

## No complexity-class claim

**No `Complexity.EXPTIME` membership is claimed, and none follows.** What is proved is a
charge bound for an instrumented evaluator whose value is a decision about an encoded input
string. The gap to a class membership is the one
[the encoded topic](pds-encoded-input.md) surveys: no machine is charged (nothing maps a
`Cost.Charged` charge to `UniformHaltingClock.Program.Returns` steps), no `Tok`-to-`Bool`
alphabet adapter exists, and `Complexity.Language` is a predicate on `Nat` rather than on
strings. The fuel arithmetic above is a further, concrete item on that list.

The first stage of the decoder now **exists as a real machine**, with its transition count
proved: see [the machine bridge](pds-machine-bridge.md), which also lists in order what
separates one verified stage from a decider.

## Kept separate

Classical and generalized APDA normalization stays in
[the alternating topic](pushdown-alternating.md) and
[the reduction](alternating-pushdown-systems.md); conjunctive grammars and the synchronized
correspondence stay in [conjunctive grammars](conjunctive-grammar.md), and the
pushdown-to-grammar reverse in [the pushdown topic](pushdown.md).
