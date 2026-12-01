# JSON kernel benchmarks: list vs KBytes/KTokens

Deterministic kernel-reduction wall-clock measurements comparing the RFC 8259
JSON demo's list-based path (`Silmaril.Formats.JsonDemo.{Lexer.Defs,Defs}`)
against two KBytes cursor variants:

| Variant | Input structure | Per-byte cost |
|---------|----------------|--------------|
| list | `List UInt8` tail-linked | O(1) `List.tail` per byte |
| KBytes single leaf (`klexBytes`) | Whole input as one bignum | O(n/W) shift per byte |
| KBytes balanced (`KBytes.canon c`) | ≤c-byte leaves, left-balanced tree | O(log n) descent + O(1) on ≤c-byte leaf |

## Background

The JSON demo exposes two independent implementations:

| Path | Lex input | Token store | Byte access | Token access |
|------|-----------|-------------|-------------|--------------|
| List | `List UInt8` | `List Token` | `List.head?` O(1)/step | `List.head?` O(1)/step |
| K | `KBytes` | `KTokens Token` (balanced `Seq .left`) | `KBytes.get?` varies | `Seq.get?` O(log n)/step |

**KBytes leaf vs balanced tree.**
`klexBytes : List UInt8 → Except LexError KLexed` packs the input into a
single unbounded KBytes leaf via `KBytes.leaf n (KBytes.leVal bytes)`.
Each byte access on that leaf requires
`(leVal_value >>> 8*offset) % 256` — bignum shift on an n×8-bit number,
costing O(n/W) per byte where W = 64.
For n bytes this gives O(n²/W) total byte-reads vs O(n) for the list path.

The K path's bounded-access advantage appears only when the input is a
**balanced tree with bounded leaves**, e.g. from `KBytes.canon 8` or from
the production `include_bytes` elaborator (chunk size 4096).

`k-lex-canon-8` in this benchmark uses `KBytes.canon 8` to split the flat
bignum before lexing; each `get?` call descends at most ⌈log₂(n/8)⌉ levels
and then shifts on a ≤64-bit leaf — always in the GMP fast path.

## Kernel evidence

`JsonFixture.lean` proves small-workload `rfl` examples — definitional
equality in Lean's kernel — with no axioms beyond the standard
(`propext`, `Classical.choice`, `Quot.sound`).

The CI fixture excludes cross-agreement examples on `ntf` (17 bytes) because
the kernel must reduce both parsers simultaneously on a 136-bit bignum, taking
several minutes of kernel time above the CI budget.  Those examples were
verified once in full (CI run 46560024876, `nightly-2026-11-05`, all 15 rfl
ok) and are documented here; the ongoing fixture uses 7-byte inputs for the
cross-agreement and canon variants.

The CI fixture covers:

| Group | Inputs | Probes |
|-------|--------|--------|
| List path | `[1,2,3]`, `{"a":1}`, `[null,true,false]` | `lex`, `parse` (4 total) |
| K path (single leaf) | same 3 inputs | `klexBytes.toLexed`, `kparseBytes` (4 total) |
| Cross-path agreement | `[1,2,3]`, `{"a":1}` (7 bytes only) | `parse = kparseBytes` (2 total) |
| K path (balanced, canon 4) | `[1,2,3]` (7 bytes) | `klex.canon.toLexed`, `kparse.canon` (2 total) |

Compile the fixture after building the library:

```sh
lake build --wfail +Silmaril.Formats.JsonDemo.KParser.Defs
time lake env lean -DautoImplicit=false -DwarningAsError=true \
    benchmarks/json-kernel-bench/JsonFixture.lean
```

## Timing benchmark

`bench.py` times six probes for each array size n:

| Probe | Statement | Measures |
|-------|-----------|---------|
| `list-lex` | `lex bytes = .ok lex_expected` | List cursor lex (O(n)) |
| `k-lex-leaf` | `(klexBytes bytes).map (·.toLexed) = .ok lex_expected` | **Single unbounded leaf** lex + project; each byte: O(n/W) bignum |
| `k-lex-canon-8` | `(klex (KBytes.canon 8 (KBytes.leaf n leVal bytes))).map … = .ok …` | **Balanced ≤8-byte leaves**; each byte: O(log n) + O(1) on ≤64-bit leaf |
| `list-parse` | `parse bytes = .ok value` | List lex + parse |
| `k-parse-leaf` | `kparseBytes bytes = .ok value` | **Single unbounded leaf** lex + parse |
| `list-parse-stage` | `parseTokens lex_expected = .ok value` | List parse only (pre-lexed; no lex overhead) |

The workload is the compact JSON array `[0,1,...,n-1]`.
Expected values are computed by the Python model; `rfl` forces the kernel to
confirm them.  Each probe runs in an isolated temp file; `maxHeartbeats` is
disabled.  Wall-clock time includes ~0.3 s Lean start-up and import, constant
across all probes.

```sh
# Build once:
lake build --wfail +Silmaril.Formats.JsonDemo.KParser.Defs
# Run the benchmark (default sizes 10, 30, 100):
python3 -I benchmarks/json-kernel-bench/bench.py
# Custom sizes:
python3 -I benchmarks/json-kernel-bench/bench.py 5 10 20 50 100
```

Output columns: `n`, `probe`, `seconds`, `status`.

## Measured results

The table below was produced by the CI `check-integrations-tools` step with
`python3 -I benchmarks/json-kernel-bench/bench.py 5 10 20` triggered when
`+Silmaril.Formats.JsonDemo.KParser.Defs` is in `CHECK_TARGETS`.
Toolchain: `leanprover/lean4:nightly-2026-11-05` (Lake 5.0.0).
Each probe is a single run; no averaging.

Toolchain `leanprover/lean4:nightly-2026-11-05`; CI run 46560024876,
job 142344885870; command `python3 -I benchmarks/json-kernel-bench/bench.py 5 10 20`.
One run per probe; no averaging.  `bytes` = length of the compact JSON array
`[0,1,...,n-1]` in UTF-8.

| n | bytes | probe | seconds | status |
|---:|------:|-------|--------:|--------|
| 5 | 11 | list-lex | 0.48 | ok |
| 5 | 11 | k-lex-leaf | 0.49 | ok |
| 5 | 11 | k-lex-canon-8 | 0.49 | ok |
| 5 | 11 | list-parse | 0.48 | ok |
| 5 | 11 | k-parse-leaf | 0.49 | ok |
| 5 | 11 | list-parse-stage | 0.48 | ok |
| 10 | 21 | list-lex | 0.50 | ok |
| 10 | 21 | k-lex-leaf | 0.51 | ok |
| 10 | 21 | k-lex-canon-8 | 0.52 | ok |
| 10 | 21 | list-parse | 0.49 | ok |
| 10 | 21 | k-parse-leaf | 0.50 | ok |
| 10 | 21 | list-parse-stage | 0.47 | ok |
| 20 | 51 | list-lex | 0.51 | ok |
| 20 | 51 | k-lex-leaf | 0.55 | ok |
| 20 | 51 | k-lex-canon-8 | 0.61 | ok |
| 20 | 51 | list-parse | 0.50 | ok |
| 20 | 51 | k-parse-leaf | 0.55 | ok |
| 20 | 51 | list-parse-stage | 0.47 | ok |

All 18 probes completed with status `ok`.  At these sizes (n = 5–20,
11–51 bytes), all probes are dominated by Lean import and elaboration
overhead (~0.47–0.50 s); the bignum overhead of `k-lex-leaf` / `k-parse-leaf`
becomes measurable only at larger n (≥ 50), where the O(n²/W) shift cost
exceeds the import baseline.

Re-produce with:

```sh
lake build --wfail +Silmaril.Formats.JsonDemo.KParser.Defs
python3 -I benchmarks/json-kernel-bench/bench.py 5 10 20
```

## Notes

- Microbenchmarks do not prove asymptotic or speedup claims.
- Each probe is a single run; no averaging.  Re-run for stability.
- Times include Lean import (~0.3 s) and are therefore not suitable for
  sub-second measurements.
- `kParseTokens` uses `Seq.get?` (O(log n) tree traversal per token) vs
  `parseTokens`'s O(1) `List.head?`.  For the benchmark sizes the constant
  factor is visible.
- Span data (`KToken.span`) is a by-product of the K lex pass and not present
  in the list path; this benchmark does not evaluate span correctness (that is
  covered by `KLexer.Tests`).
- The canon variant's canonicalisation pass (`KBytes.canon`) is itself O(n)
  plus O(n/W) bignum reads from the flat leaf; the bench measures it as part
  of the total proof-check time.
