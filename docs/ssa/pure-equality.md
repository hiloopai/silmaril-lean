# Replay an equality for one pure SSA output

The [Lean client](../../Silmaril/SSA/PureEq/Tests.lean) checks three original
examples. The optional [Rust producer](../../tools/ssa-egg/src/main.rs)
saturates an e-graph with egg, extracts a minimum-tree-size representative
for the optimization, and converts egg's annotated flat explanation to two
DAGs. Lean needs only the checked-in JSON files. Neither Rust nor an e-graph
is part of the proof. For a caller-selected pair of outputs, see
[external requests and the guarded graph comparison](egg-requests.md).

| Fixture | Requested equality | Premise | Attempts / hits | Iterations / rule searches / new applications | Proof steps |
| --- | --- | --- | --- | --- | --- |
| [Optimization](../../examples/ssa/pure-eq/optimize.json) | `mix(a, a) = mix(f(x), f(x))`, where `a = f(x + (y xor y))` | None | 1 / 1 | 3 / 6 / 2 | 15 |
| [Congruence](../../examples/ssa/pure-eq/congruence.json) | `f(y) = f(x)` | `x = y` | 1 / 1 | 2 / 6 / 1 | 2 |
| [Open](../../examples/ssa/pure-eq/open.json) | `f(y) = f(x)` | None | 1 / 0 | 1 / 2 / 0 | 0 |

Each attempt searches for one output equality. A hit means the endpoints
share an e-class. The simple scheduler searches every rule once per
iteration. Applications count egg's newly applied rewrites. A miss supplies
no proof and says nothing about inequality. Search counts are diagnostics.

## Use the library

Import [`Silmaril.SSA.PureEq.Thms`](../../Silmaril/SSA/PureEq/Thms.lean)
for the proof API and [`Json.Elab`](../../Silmaril/SSA/PureEq/Json/Elab.lean)
to read a local file. The namespace is `Silmaril.SSA.PureEq`.

1. Specify the ordered input and symbol bindings in a `Signature`. Write the
   `Equation` to prove and the premise equations independently of the file.
   All values have the same type `BitVec s.width`. An input or symbol is a
   bounded index into the corresponding table of `s`.
2. Reify a `Certificate` with `pure_eq_json% "file.json"`, relative to the
   Lean source. Prove `check ps goal cert = true` with `by decide +kernel`.
   For a runtime client, `decode text` returns `Except String Document`.
   Decoding alone does not establish validity.
3. Use `check_closed accepted m` for an empty premise list. Otherwise supply
   `hp : Satisfies m ps` to `check_sound accepted m hp`. The result is
   `goal.Holds m`, equality of the two interpreted values in the same model.

The [definitions](../../Silmaril/SSA/PureEq/Defs.lean) expose the intermediate
judgment `Derives ps a b`. Every successful replay step carries a derivation.
`check_derives` recovers the final one. The
[induction on derivations](../../Silmaril/Proofs/SSA/PureEq/Sound.lean)
uses equality congruence and the two width-polymorphic Lean bitvector
lemmas. The file cannot introduce a theorem, a hypothesis or executable
syntax. The JSON reader, quotation, search statistics, extraction cost
and correspondence to the original bytes are outside the soundness theorem.
Even an incorrect producer or reader must supply data that checks against
the caller's goal and premises.

## Scope and integration

The region is a straight-line DAG with a single selected result. Uses
refer to earlier definitions. Its semantics follows these edges to form a
pure expression. The model assigns values to inputs and mathematical
functions to unary and binary symbols. Only modular addition, bitwise xor
and zero have fixed interpretations. No memory, control flow, calls,
poison, undefined behavior, flags, trapping arithmetic or mixed widths
are modeled. A symbol with a suggestive name still denotes only a pure
function. There is no claim of whole-program equivalence, completeness,
optimality or termination of a source program.

An institution client can use `Derives.sound` pointwise after identifying
the bindings, denotations and premise proofs for its own judgment.
Transport to a different signature or calculus requires a separate proof.
This independent topic introduces no new numbering in
[Neel Krishnaswami's SSA development](../../NOTICES/KrishnaswamiSSA/README.md)
and imports none of its calculi.

## Read the fixture in a CFG viewer

The envelope has `format = "silmaril.ssa.pure-eq.v1"`, `search` and
`certificate`. Display it as a single pure region. Keep node, proof,
premise and signature indices in separate zero-based spaces. No index
identifies an external CFG block or an e-class.

| Certificate field | Meaning |
| --- | --- |
| `signature` | Width and ordered `inputs`, `unary`, `binary` names. The entire signature must equal the caller's. |
| `nodes` | Position defines a value once. `input.slot` selects an input. `unary` and `binary` select their own symbol slots. `arg` or ordered `left, right` select operands. `add` and `xor` have two operands. `"zero"` is a leaf. |
| `premises` | Ordered `{lhs, rhs}` node pairs. After resolution the entire list must equal the caller's premise list. |
| `lhs, rhs` | Output node IDs. The last proof step must have these IDs and its resolved terms must equal the caller's endpoints. |
| `steps` | Position defines a proof of `lhs = rhs`. `reverse` flips the inferred equation before checking both endpoints. All proof references point backward. |

Each step has one tagged `reason`.

| Reason | Replay |
| --- | --- |
| `"refl"` | Same term on both sides. |
| `premise.id` | Select a caller premise by position. |
| `law` | Match the pair `xor-self` / `BitVec.xor_self` or `add-zero` / `BitVec.add_zero` in `rule` and `lemma`. Substitute node `x` for the sole metavariable. |
| `cong.children` | One proof ID per operand in order, including reflexivity for unchanged operands. Rebuild both sides with the same symbol or builtin. |
| `trans.first, trans.second` | Compose two proofs with the same middle term. |

In the optimization, highlight output nodes 5 and 13. Proofs 3 and 7
change the argument of `f`. Each is reused under both operand positions
of `mix`. Proof 14 joins proofs 12 and 13. In the conditional example,
proof 0 uses premise 0 backward and proof 1 lifts it under `f`. Show the
premise as an obligation. An empty step list means the goal is still open.
A viewer should never label an equality verified from `search.hits`.

## Bounds

- The producer accepts the three named examples and [bounded requests](egg-requests.md). Egg has limits of
  8 iterations, 128 e-nodes and 2 seconds per run. These are runner stop
  checks. There is no hard process deadline. Export requires saturation and at
  most 128 expanded explanation-tree entries before flattening and 32
  flat terms. These limits apply after egg constructs the explanation.
- The [decoder](../../Silmaril/SSA/PureEq/Json/Defs.lean) accepts at most
  65,536 UTF-8 bytes, 16 levels of nesting, unescaped strings and
  unsigned integers of at most 6 digits. Duplicate keys, unknown fields
  and unknown variants fail. Law IDs are at most 32 bytes each.
- Replay accepts widths 1–64, at most 32 distinct nonempty binding names
  of at most 32 bytes each, 64 distinct nodes, 32 premises and 128 steps.
  Each node expands to at most 128 term constructors. All entries are
  checked, including unused ones. These bounds do not guarantee a
  particular kernel reduction time.

## Reproduce

Run from the repository root with its pinned Lean toolchain. Re-elaborate
the client explicitly after changing external JSON because Lake can reuse
an object built with older file contents.

```sh
make check CHECK_TARGETS='+Silmaril.SSA.PureEq.Thms +Silmaril.SSA.PureEq.Json.Elab +Silmaril.SSA.PureEq.Tests'
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/SSA/PureEq/Tests.lean
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/pure-eq/Decoder.lean
lake env leanchecker --fresh Silmaril.SSA.PureEq.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/pure-eq/Audit.lean
node tests/ssa/krishnaswami/check_docs.cjs
python3 tests/ssa/krishnaswami/check_current.py --indices
```

The client includes kernel-checked rejection of altered bindings, laws,
substitutions, orientations, child contexts, proof links, premises and
endpoints. The [decoder tests](../../tests/ssa/pure-eq/Decoder.lean)
exercise malformed wire inputs. The
[axiom audit](../../tests/ssa/pure-eq/Audit.lean) traverses all topic
declarations and their dependencies with private bodies available.

The optional Rust tests compare the three named examples and the guarded
request's output byte for byte. Rust 1.90.0, egg 0.11.0, serde 1.0.230
and serde_json 1.0.145 are pinned.
[Cargo.lock](../../tools/ssa-egg/Cargo.lock) records transitive versions
and registry checksums. The default Lake build never invokes Cargo.

```sh
cd tools/ssa-egg
cargo fmt --check
RUSTFLAGS=-Dwarnings cargo test --locked -j 4
cargo run --locked -- optimize
```

## References

- Willsey et al., [egg: Fast and Extensible Equality Saturation](https://doi.org/10.1145/3434304),
  POPL 2021. See also the [egg explanation API](https://docs.rs/egg/0.11.0/egg/struct.Explanation.html).
- SMT-LIB [FixedSizeBitVectors](https://smt-lib.org/theories-FixedSizeBitVectors.shtml)
  and [QF_BV](https://smt-lib.org/logics-all.shtml#QF_BV) for the mathematical operations.
- [RFC 8259](https://www.rfc-editor.org/rfc/rfc8259) for JSON. The wire profile above
  deliberately accepts a subset.
