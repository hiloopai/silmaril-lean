# Request an equality and compare two guarded SSA graphs

Run the optional producer from `tools/ssa-egg`. It reads one JSON document
from standard input and writes one [PureEq document](pure-equality.md)
to standard output. The [request](../../examples/ssa/pure-eq/guarded-request.json)
and [generated certificate](../../examples/ssa/pure-eq/guarded.json) are
small, complete examples. No producer runs in the default Lake build.

```sh
cargo run --quiet --locked -j 4 -- request < ../../examples/ssa/pure-eq/guarded-request.json
```

## Specify the exact pair

This smaller request asks for congruence under one input equality.

```json
{
  "format": "silmaril.ssa.pure-eq.request.v1",
  "signature": {"width": 16, "inputs": ["x", "y"], "unary": ["f"], "binary": []},
  "nodes": [
    {"input": {"slot": 0}},
    {"input": {"slot": 1}},
    {"unary": {"slot": 0, "arg": 0}},
    {"unary": {"slot": 0, "arg": 1}}
  ],
  "premises": [{"lhs": 0, "rhs": 1}],
  "lhs": 2,
  "rhs": 3
}
```

The [reader](../../tools/ssa-egg/src/request.rs) accepts up to 16,384
bytes of UTF-8 JSON. All fields are required. Duplicate and unknown
fields, positional arrays in place of objects, and trailing documents fail.

| Field | Contract |
| --- | --- |
| `signature` | One width from 1 to 64, at most 16 names across the three ordered tables together. Names are globally distinct, each 1–32 ASCII letters, digits or underscores. |
| `nodes` | 1–32 distinct nodes. Array positions are zero-based SSA value IDs. An operand must precede its use. Every node, including an unused one, must expand to at most 32 term constructors. |
| `premises` | 0–4 ordered pairs of distinct **input node IDs**. A pair may occur only once in either direction. Its array position is the proof's premise ID. |
| `lhs`, `rhs` | Two node IDs, in the requested order. Identical IDs are allowed. |

The complete node vocabulary is `"zero"`, `input {slot}`, `unary {slot, arg}`,
`binary {slot, left, right}`, `add {left, right}` and `xor {left, right}`.
Use the tagged objects shown in the request. Slot numbers index the
corresponding signature table. An uninterpreted function named `add`
remains distinct from builtin addition. Names are labels only.

The [producer](../../tools/ssa-egg/src/main.rs) constructs egg nodes by
tag and slot. It seeds both exact outputs and both sides of each input
equality. The only patterns are the two builtin laws and ground input
pairs. Requests cannot contain patterns, program text, paths, lemma
names or instructions. Extraction is reserved for the named `optimize`
example. Request mode preserves the signature, premise order, output IDs
and entire input node prefix. Explanation intermediates follow that prefix.

## Interpret the response

- A hit supplies a candidate explanation. Only a successful Lean check
  against an independently stated equation establishes the equality.
- A saturated miss has zero hits and an empty proof table. It leaves the
  obligation open. It establishes no negative fact.
- Invalid requests, runner limits or unsupported explanations produce a
  diagnostic on standard error and a nonzero exit. No proof is emitted.

The [search and replay bounds](pure-equality.md#bounds) apply. Egg's
2-second runner limit does not cover input, explanation construction,
serialization or Lean. The producer counts at most 128 tree occurrences
including shared children before flattening. It exports at most 32 flat
terms, 64 nodes, 128 proof steps and 65,536 bytes. There is no
completeness, hard process deadline or verified parser claim.

## Bind the equation in Lean

Import [`Silmaril.SSA.EggDiamond.Thms`](../../Silmaril/SSA/EggDiamond/Thms.lean).
The [definitions](../../Silmaril/SSA/EggDiamond/Defs.lean) use the
independently declared slots and premise from
[`PureEqSimulation.Example`](../../Silmaril/SSA/PureEqSimulation/Defs.lean).
They specify the following true-arm comparison before reading any file.

| Stage | Expression |
| --- | --- |
| Branched source | `blend(scale(a + (b xor b)), a)` |
| Eager target | `blend(scale(b), b)` |
| Required on this arm | `a = b` |

The producer recorded one attempt, one hit, three iterations, nine rule
searches and three new applications. The 19-step explanation reuses
premise proof 0 under both operands of `blend`. Steps 7 and 12 apply
xor-self and add-zero. Step 18 links the requested nodes 5 and 7.

`pure_eq_json%` quotes only the certificate. `accepted` checks it by
kernel reduction. `compare_of_check` takes any certificate that checks
for the fixed goal and premise. `valid` instantiates the
[graph bridge](algebraic-simulation.md) from
[PR #12897](https://github.com/hiloopai/silmaril-lean/pull/12897).
For **every** lawful model the branched source and eager target agree
under the guard. The false arm computes `a xor b` without any equality
premise. Both preserve the world and emit no events.

`rejects_premises` and `rejects_outputs` exercise missing or reversed
premises and wrong equations in the same vocabulary. `guard_needed`
separately refutes an unguarded comparison by running both concrete graphs
on inputs 3 and 5. They return 10 and 16. This counterexample comes from
the graph semantics. A failed search or certificate check cannot supply it.

The adapter interprets only total pure symbols. It gives no totality or
rewriting rule for ordered operations, memory, poison, calls or arbitrary
control flow. See [Neel Krishnaswami's SSA attribution](../../NOTICES/KrishnaswamiSSA/README.md)
and the [egg, SMT-LIB and JSON references](pure-equality.md#references).

## Reproduce

Run from the repository root. The original [PureEq regressions](pure-equality.md#reproduce)
remain available.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.EggDiamond.Thms +Silmaril.SSA.PureEq.Tests'
lake env leanchecker --fresh Silmaril.SSA.EggDiamond.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/ssa/krishnaswami/ClosureAudit.lean 0 EggDiamond PureEqSimulation
(cd tools/ssa-egg && cargo fmt --check && RUSTFLAGS=-Dwarnings cargo test --locked -j 4)
bash tools/ssa-egg/tests/replay.sh
```

The [CLI tests](../../tools/ssa-egg/tests/requests.rs) cover input rejection,
chained premises, distinct slots, a nonminimal target and a miss. The
[fresh replay test](../../tools/ssa-egg/tests/replay.sh) regenerates the
guarded file byte for byte and proves the graph comparison from a renamed
copy. It puts a second genuine hit under the expected filename. Lean
accepts that certificate for its own equation and rejects it for the
original goal. This test re-reads both files independently of Lake's
cached modules.
