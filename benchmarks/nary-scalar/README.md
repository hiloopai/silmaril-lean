# N-ary scalar benchmark

Times kernel routing on `NTokens UInt8`, `NBytes`, `KBytes` and `KTokens UInt8` trees from
[`Silmaril/Prelude/NTokens`](../../Silmaril/Prelude/NTokens),
[`Silmaril/Prelude/NBytes`](../../Silmaril/Prelude/NBytes),
[`Silmaril/Prelude/Bytes`](../../Silmaril/Prelude/Bytes) and
[`Silmaril/Prelude/Tokens`](../../Silmaril/Prelude/Tokens).

`NTokens` and `NBytes` cache a **single scalar** per node — token count or byte length
respectively.  `KBytes` caches the total byte length at each node.  `KTokens` stores
tokens in a canonical left-packed binary tree.  The benchmark measures how the cached
scalar trades off against arity, depth and representation for routing cost.

**Relationship to `benchmarks/measured-text`**: that benchmark holds the same bytes in
eight representations and times full text queries (counts, line lookup, edit, join).  This
benchmark focuses on tree **structure**: routing cost as a function of arity and depth.
It reuses the same corpus generator and `#kernel_time` / `#kernel_refl` harness.

**Extension point for dual storage**: a follow-up benchmark for `NDualTree`/`NDualTokens`
(provisional names from #7533; caching both token count and byte offset per node) will add
`ndual` representations here once that PR lands.

---

## Representations

| name | arity | type | leaf | mode |
|------|-------|------|------|------|
| `ntok2` | 2 | `NTokens UInt8` | 1 byte token | prebuilt |
| `ntok4` | 4 | `NTokens UInt8` | 1 byte token | prebuilt |
| `ntok8` | 8 | `NTokens UInt8` | 1 byte token | prebuilt |
| `ntokFlat` | N | `NTokens UInt8` | 1 byte token, depth 1 | prebuilt |
| `nbytes1b2` | 2 | `NBytes` | single-byte leaf `(1, b)` | prebuilt |
| `nbytes1b4` | 4 | `NBytes` | single-byte leaf `(1, b)` | prebuilt |
| `nbytes1b8` | 8 | `NBytes` | single-byte leaf `(1, b)` | prebuilt |
| `kbytes_bin` | 2 | `KBytes` | `KBytes.leaf 1 b` | prebuilt |
| `ktok_bin` | 2 | `KTokens UInt8` | binary via `KTokens.ofList` | build |

Trees are **balanced**: each internal node has up to `arity` children split as evenly as
possible.  `ntokFlat` has all N leaves directly under one root (depth 1), so `get?` does a
linear scan of the size list rather than recursing.

**Structural duplicate control (not in REPS)**: `ntokFin2` (binary `NTokens UInt8` via
`NTokens.ofFin 2`) is not measured as a distinct representation.  In prebuilt mode, `bench.py`
emits plain `NTree.branch` nodes — identical to `ntok2`.  `NTokens.ofFin 2` unfolds to the
same `NTree.branch` constructor, so the kernel sees no structural difference.  It is kept in
`bench.py` as a labeled structural duplicate control and in `Defs.lean` as a documentation
example.  Its rows from earlier runs remain in the CSV.

---

## Queries

`get?` uses the cached scalar at each node for routing — it never flattens.

| query | NTokens expression | NBytes expression | KBytes expression | KTokens expression |
|-------|--------------------|-------------------|-------------------|--------------------|
| `get0` | `get? t 0` | `get? t 0` | `get? t 0` | `get? t 0` |
| `getMid` | `get? t (N/2)` | `get? t (N/2)` | `get? t (N/2)` | `get? t (N/2)` |
| `getEnd` | `get? t (N-1)` | `get? t (N-1)` | `get? t (N-1)` | `get? t (N-1)` |
| `getOOB` | `get? t N = none` | `get? t N = none` | `get? t N = none` | `get? t N = none` |
| `count` | `t.tokenCount = N` | `t.byteLen = N` | `t.len = N` | `t.size = N` |
| `wf` | `t.wf = true` | `t.wf = true` | `t.wf = true` | `t.size = N` ★ |

★ `KTokens` has no `wf` field.  The `wf` row for `ktok_bin` substitutes `t.size = N` —
the same claim as the `count` row — so for `ktok_bin` the two columns are **not distinct
measurements**.  Both are dominated by build cost in build mode; neither represents a
well-formedness traversal.  See the Caveats section.

`count` reads directly from the root's cached scalar (O(1) work after construction).  `wf`
re-traverses all nodes to verify their caches agree.

---

## Mode: prebuilt and build

Python generates a complete tree literal for all representations except `ktok_bin`.

**Prebuilt mode** (NTokens, NBytes, kbytes_bin): the kernel receives a fully-elaborated
tree as a constant and routes without constructing anything.

**Build mode** (ktok_bin): the kernel builds the tree via `KTokens.ofList` during
elaboration, then times the routing query.  `Tree.Canonical` is not `Decidable`, so
a prebuilt literal with an embedded proof is not feasible.  A `#kernel_refl benchSized`
warms the cache before the timed calls.

Builder functions (`ntokNAry`, `nbytesNAry`) are defined in `Defs.lean` for documentation
and for future build-mode comparison, but they produce terms that the kernel cannot reduce
within its depth limit for inputs of the sizes benchmarked here.

---

## Decoder pin

Results in `results-2026-12-04-kernel.csv` were measured against:

| item | value |
|------|-------|
| NTree/NTokens/NBytes commit | `351674395e63c8abf1931dd3f08598433f9e8662` |
| commit subject | `prelude/n-ary-storage: add NTree, NTokens, NBytes with routing proofs` |
| commit date | 2026-12-01 |
| toolchain | `leanprover/lean4:nightly-2026-11-05` |
| KBytes module | `Silmaril.Prelude.Bytes.Thms` (same commit) |
| KTokens module | `Silmaril.Prelude.Tokens.Thms` (same commit) |

If the decoder is updated, re-run and add a new dated CSV.  The packed-byte /
segment-tree benchmark sub-session pins its KBytes decoder commit independently.

---

## Shared harness APIs

`benchmarks/harness.py` exports `HARNESS`, `corpus_bytes(n)` and `corpus(n_lines)`
for reuse by other sub-sessions.  The n-ary bench keeps a self-contained inline
copy so it runs without importing across benchmark directories.

**CSV column contract** (for comparison with other sub-sessions):

```
rep, arity, query, bytes, run, status, baseline_ms, first_ms, second_ms, wall_s, max_rss_kib
```

- `baseline_ms`: kernel time for `#kernel_time 1 = 1` (empty proof overhead)
- `first_ms`: **first timed** `#kernel_time <claim>` — kernel cold w.r.t. this claim
- `second_ms`: **repeated timed** `#kernel_time <claim>` — hypothesized cache effect
  (the kernel's whnf cache is shared within a module; not independently isolated)
- `status`: `ok` | `timeout` | `deep-recursion` | `evaluates-to-false` | `error`

---

## Results

Measured on this machine; `first_ms` = first timed `addDecl` call; runs = 2 each.
All 360 cases passed with `status = ok`.

**Cohorts** (all measured at library commit `351674395e`, main HEAD `2178d24c59`):
- **Original** (N = 32, 128, 512): `ntok2`, `ntok4`, `ntok8`, `ntokFlat`, `nbytes1b2`,
  `nbytes1b4`, `nbytes1b8` — 252 rows.
- **Matched binary baseline** (N = 32, 128, 512): `kbytes_bin`, `ktok_bin` — 72 rows.
- **Legacy duplicate** (N = 32, 128, 512): `ntokFin2` (structural duplicate of `ntok2`;
  preserved in CSV but not summarised) — 36 rows.

### N=32 bytes, kernel `first_ms` (median of 2 runs)

| representation | arity | get0 | getMid | getEnd | getOOB | count | wf |
|----------------|-------|-----:|-------:|-------:|-------:|------:|---:|
| `ntok2` | 2 | 1.5 | 1.3 | 1.8 | 0.6 | 0.2 | 10.2 |
| `ntok4` | 4 | 1.1 | 1.3 | 1.5 | 0.6 | 0.2 | 8.6 |
| `ntok8` | 8 | 1.0 | 1.6 | 1.9 | 0.9 | 0.2 | 5.9 |
| `ntokFlat` | N | 0.9 | 2.5 | 2.7 | 1.4 | 0.3 | 4.3 |
| `nbytes1b2` | 2 | 1.2 | 1.4 | 1.7 | 0.5 | 0.2 | 10.2 |
| `nbytes1b4` | 4 | 0.9 | 1.3 | 1.7 | 0.6 | 0.2 | 7.7 |
| `nbytes1b8` | 8 | 0.9 | 1.4 | 1.5 | 0.7 | 0.2 | 6.9 |
| `kbytes_bin` | 2 | 0.8 | 1.0 | 1.1 | 0.2 | 0.2 | 1.6 |
| `ktok_bin` ★ | 2 | 6.4 | 9.1 | 6.5 | 5.6 | 4.6 | 6.0 |

### N=128 bytes, kernel `first_ms` (median of 2 runs)

| representation | arity | get0 | getMid | getEnd | getOOB | count | wf |
|----------------|-------|-----:|-------:|-------:|-------:|------:|---:|
| `ntok2` | 2 | 1.6 | 1.9 | 2.0 | 0.5 | 0.2 | 27.6 |
| `ntok4` | 4 | 1.3 | 2.4 | 2.0 | 0.6 | 0.2 | 24.0 |
| `ntok8` | 8 | 1.4 | 1.5 | 2.6 | 0.7 | 0.2 | 24.7 |
| `ntokFlat` | N | 1.0 | 6.4 | 10.5 | 4.7 | 0.3 | 17.2 |
| `nbytes1b2` | 2 | 1.4 | 1.7 | 1.9 | 0.5 | 0.2 | 29.4 |
| `nbytes1b4` | 4 | 1.2 | 1.7 | 2.0 | 0.6 | 0.2 | 23.8 |
| `nbytes1b8` | 8 | 1.5 | 1.5 | 2.3 | 0.8 | 0.2 | 18.6 |
| `kbytes_bin` | 2 | 1.0 | 1.0 | 1.2 | 0.3 | 0.2 | 4.4 |
| `ktok_bin` ★ | 2 | 24.8 | 25.0 | 26.7 | 23.1 | 28.7 | 24.8 |

### N=512 bytes, kernel `first_ms` (median of 2 runs)

| representation | arity | get0 | getMid | getEnd | getOOB | count | wf |
|----------------|-------|-----:|-------:|-------:|-------:|------:|---:|
| `ntok2` | 2 | 2.3 | 2.4 | 2.6 | 0.7 | 0.2 | 83.6 |
| `ntok4` | 4 | 1.8 | 1.6 | 3.0 | 0.6 | 0.2 | 61.4 |
| `ntok8` | 8 | 1.2 | 1.5 | 2.7 | 0.8 | 0.2 | 59.2 |
| `ntokFlat` | N | 0.9 | 15.9 | 31.5 | 15.2 | 0.2 | 54.2 |
| `nbytes1b2` | 2 | 1.8 | 1.8 | 3.1 | 0.6 | 0.2 | 92.5 |
| `nbytes1b4` | 4 | 1.5 | 1.5 | 2.2 | 0.6 | 0.2 | 55.3 |
| `nbytes1b8` | 8 | 1.0 | 1.6 | 2.8 | 0.9 | 0.2 | 61.0 |
| `kbytes_bin` | 2 | 1.1 | 0.9 | 1.0 | 0.2 | 0.1 | 14.9 |
| `ktok_bin` ★ | 2 | 142 | 140 | 138 | 167 | 153 | 149 |

★ `ktok_bin` is build mode (kernel constructs via `KTokens.ofList`); all timings are
dominated by construction cost and are not comparable to prebuilt routing times.

**Legacy duplicate rows**: 36 rows with `rep=ntokFin2` are preserved in the CSV (see
cohort table above and Representations section) but not summarised in any table.

Times in milliseconds, `first_ms` column.  Baseline (empty proof `1 = 1`) ≈ 0.15 ms.

---

## Observations

**Routing (get0/getMid/getEnd)**

**Matched prebuilt layout comparison: `kbytes_bin` vs `nbytes1b2`**

Both are prebuilt balanced binary trees with single-byte leaves.  They differ in two ways:
(a) return type — `KBytes.get? → Option UInt8` vs `NBytes.get? → Option Nat`; (b) leaf
decoder — `KBytes.leaf len val` stores the byte packed into `val`, while `NBytes` uses a
`(Nat × Nat)` pair.  The routing mechanism also differs: `KBytes` descends by an `if` test
on the cached `l.len` field; `NBytes` calls `NTree.findChild` which scans the `childSize`
list.  At N=32, `kbytes_bin` get0=0.8ms vs `nbytes1b2` get0=1.2ms; at N=128 1.0ms vs
1.4ms; at N=512 1.1ms vs 1.8ms.  The `KBytes` per-node test (single comparison) is
consistently cheaper than `findChild` (two list entries for binary), across all three sizes.

Right descent in `KBytes.read` requires **two** tests at each node: first
`off + w ≤ l.len` (false → not fully within left child), then `l.len ≤ off` (true → fully
within right child).  Cross-boundary reads exhaust both tests.  Left descent succeeds on
the first test alone.

For `ntok2` vs `nbytes1b2` (NTokens vs NBytes, same arity and layout): routing times are
nearly identical at every size (e.g. N=512 get0: 2.3ms vs 1.8ms within noise), confirming
that the leaf type (`UInt8` vs `(Nat × Nat)`) is not the source of the `kbytes_bin` speedup.

- `getMid` and `getEnd` cross between arities within NTokens/NBytes at both N=128 and
  N=512; no single arity dominates for all positions with only 2 trials.
- `ntokFlat` (depth 1) has fast get0 but `getMid` and `getEnd` degrade with N (6.4/10.5ms
  at N=128) because `findChild` scans the entire size list sequentially.

**OOB (getOOB)**

- OOB cost is **not** guarded by a cheap `totalSize ≤ n` early exit.  `NTree.get?` calls
  `findChild csz k` which does a **sequential scan** of the child-size list; it returns
  `none` only after exhausting the entire list.  OOB cost is O(arity at root): 2
  comparisons for binary, N comparisons for flat.
- `kbytes_bin` OOB is cheap (0.2–0.3ms at N=32/128): `KBytes.get?` checks `if i < t.len`
  at the root — a single comparison against the cached length.
- `ntokFlat` OOB at N=128 is 4.7ms because `findChild` scans all N entries before returning
  `none`.
- `ktok_bin` OOB (~5–23ms) includes the full build cost; the routing check itself is fast.

**count/wf**

- `count` reads directly from the root cache: consistently ~0.2ms for all prebuilt
  representations regardless of N or arity — the kernel reduces a single `Nat` accessor.
  `kbytes_bin` count is likewise ~0.2ms.
- `wf` **traverses all nodes** recursively.  It is not an O(1) cache read; it scales with
  N and inversely with arity (fewer nodes to check for wider trees).
  Binary NTokens ≈ 27–30ms at N=128; 8-ary ≈ 19–25ms.
  `kbytes_bin` wf (4.4ms at N=128) traverses all O(N) binary nodes using simple
  `n == l.len + r.len` checks per node — faster per-node than NTree's list-based
  `wf` with `n+1` cache entries.
- `ktok_bin` "wf" (substituted as `size = N`) shows the same ~25ms build-dominated cost
  as routing; it confirms build-mode timing is construction-dominated.

**NTokens vs NBytes**

- For single-byte leaves the two representations have nearly identical routing times.
  The only structural difference is the leaf type (`UInt8` vs `Nat × Nat`), and the kernel
  evaluates both as `Nat` comparisons at every step.

**KTokens build mode (ktok_bin)**

- Build cost scales strongly with N: ~6ms at N=32, ~25ms at N=128, ~140–167ms at N=512.
  All queries within a size are roughly equal because every claim requires constructing the
  full tree.  The `#kernel_refl benchSized` warmup caches `bench.size = N` but no other
  whnf reductions that would avoid re-building the tree per claim.
- Build mode confirms `KTokens.ofList` is kernel-reducible at all three target sizes.
  It is included as a construction baseline, not as a routing comparison.
- `count` and `wf` columns for `ktok_bin` both measure `t.size = N` — the same claim.
  They are not distinct measurements; there is no `KTokens.wf`.

---

## Caveats

**Prebuilt-only for most reps**: Builder functions for NTokens/NBytes (`ntokNAryGo`,
`nbytesNAryGo`) rely on `chunkBy` and `List.map` whose reduction cost scales superlinearly
with N; for N ≥ ~16 the kernel hits its depth limit before resolving a routing query.
`count` still works in build mode because it reads directly from the root's cached scalar.
`wf` traverses all nodes and is not a cache read.

**KTokens build mode**: `ktok_bin` uses `KTokens.ofList` in build mode.  Embedding the
`Tree.Canonical` proof in a prebuilt literal was not attempted in this benchmark batch
(a `Decidable` instance for `Canonical` could be generated, but was out of scope here).

**Kernel cache warming**: within a single Lean module the kernel's whnf cache is shared
across consecutive `addDecl` calls.  The `#kernel_refl benchWf` before `#kernel_time`
pre-warms the cache for the well-formedness proof.  `second_ms` is the **repeated timed**
call; consistently a few percent below `first_ms` for most queries, hypothesized as a
cache effect but not independently isolated.

**ntokFin2 as structural duplicate**: `ntok_fin2_lit()` in bench.py emits plain
`NTree.branch` nodes at every level — identical to `ntok_nary_lit(bs, 2)`.  The timing
difference between `ntokFin2` and `ntok2` in historical runs (e.g. 1.6 vs 1.5ms, 2.1 vs
1.6ms at N=128) is within noise.  `ntokFin2` has been removed from active REPS.

**Single scalar only**: this benchmark measures the routing overhead for one cached
scalar (`tokenCount` or `byteLen`).  Dual-scalar caching (token count + byte offset)
adds one more comparison per step; a follow-up benchmark will measure that separately.

**Single-machine numbers**: the numbers above were measured on the CI/sandbox host.
Run the repro commands below on your own machine for comparable numbers.

**Two trials**: with only 2 runs per case, medians can vary significantly between
sessions.  Cross-arity winner claims (e.g. "binary is faster") should be treated as
per-N observations, not general conclusions.

---

## Repro

```bash
# 1. Build imports (verify decoder commit if re-pinning)
git show 351674395e63c8abf1931dd3f08598433f9e8662 --format="%H %s" -s
~/.elan/bin/lake build +Silmaril.Prelude.NTokens.Thms +Silmaril.Prelude.NBytes.Thms \
                       +Silmaril.Prelude.Bytes.Thms +Silmaril.Prelude.Tokens.Thms

# 2. Run benchmark (all reps, all measured sizes, 2 runs each)
python3 -I benchmarks/nary-scalar/bench.py kernel --bytes 32,128,512 --runs 2 \
  > my-results.csv 2>bench-err.log

# 3. Run only new reps (all sizes)
python3 -I benchmarks/nary-scalar/bench.py kernel --bytes 32,128,512 --runs 2 \
  --reps kbytes_bin,ktok_bin > new-reps.csv

# 4. Summarize as markdown table
python3 -I benchmarks/nary-scalar/bench.py summarize < my-results.csv

# 5. Keep generated Lean cases for inspection
python3 -I benchmarks/nary-scalar/bench.py kernel --bytes 32 --runs 1 \
  --reps kbytes_bin --queries get0 --keep /tmp/nary-cases
cat /tmp/nary-cases/kbytes_bin-get0-32.lean

# 6. Import the shared harness from another benchmark script
#    python3 -I other-bench.py  (which does: import sys; sys.path.insert(0, "benchmarks"); from harness import HARNESS, corpus_bytes)
```

Toolchain: `leanprover/lean4:nightly-2026-11-05` (see `lean-toolchain`).  
Decoder: NTokens/NBytes/KBytes/KTokens at `351674395e` (see **Decoder pin** above).

The raw CSV is at [`results-2026-12-04-kernel.csv`](results-2026-12-04-kernel.csv).
Columns: `rep, arity, query, bytes, run, status, baseline_ms, first_ms, second_ms, wall_s, max_rss_kib`.
360 total data rows (all `ok`): 252 original + 72 matched binary baseline + 36 legacy
duplicate (`ntokFin2`).  See cohort table in Results.
CI does not automatically run this benchmark; the CSV is committed as a manual artifact.

---

## Files

| file | description |
|------|-------------|
| `Defs.lean` | Lean source: builder functions, 8-byte sample literals, kernel-verified agreement examples |
| `bench.py` | Python benchmark: literal generator, `#kernel_time` harness runner, CSV output |
| `results-2026-12-04-kernel.csv` | Raw results (360 rows, 3 cohorts; see Results section) |
| `README.md` | This file |
| `../harness.py` | Shared harness: `HARNESS`, `corpus_bytes`, `corpus`, decoder commit pin |
