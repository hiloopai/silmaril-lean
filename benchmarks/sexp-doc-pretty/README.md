# S-expression pretty-printing: kernel proof-checking vs compiled runtime

`bench.py` evaluates `Silmaril.Formats.Wadler.Doc.pretty w (policy id e)`
end-to-end two ways, on Lisp workloads, for the two policies of
[`Silmaril.Formats.SExp.Pretty`](../../Silmaril/Formats/SExp/Pretty/Defs.lean)
(`compact`, `grouped`) built on the Wadler-style document renderer:

* **runtime** — compiled evaluation via `lake env lean --run`, timing `R`
  in-process iterations of the *full* pipeline `(policy id e).pretty w |>.length`
  with `IO.monoNanosNow` (process start-up and import excluded). The workload `e`
  is rebuilt each iteration from an **accumulator-dependent seed**, so the
  compiler cannot hoist the loop-invariant document build out of the loop. The
  seed is a single digit (0–9), so every iteration's output is byte-identical
  (length `n`) and the assertion `acc == n * R` confirms the build→render→length
  pipeline actually executed `R` times.
* **kernel** — the Lean kernel checking
  `example : (pretty w (policy id e)).length = L := by decide +kernel`, reported as
  `reduce_s = kernel_s − null_s`: the wall clock of that one-example file minus an
  identical file whose only example is `True := trivial`. Both files import the
  module and define the workload `wl`, so the difference is the **incremental cost
  of the `decide +kernel`** — the kernel reducing the whole pipeline (policy →
  `Doc` → `render` → `String.length`) *and* deciding the `Nat` equality, plus
  elaborating the decide term. It is **not** the cost of rendering in isolation.

`L` is the length the runtime produced, so a disagreement fails the kernel check:
the `ok` column is a genuine cross-check, not a tautology; the trailing
`# exact-string` line additionally proves the full-string equality `pretty … =
⟨runtime output⟩` by `decide +kernel` for one case.

The two columns describe **different machines** — compiled evaluation vs the
kernel's definitional reduction — so the comparison is an orders-of-magnitude
*contrast*, **not** a formal bound or a like-for-like ratio. `lean --run` is
compiled but interpreter-executed (not an `-O3` native binary), so it is not a
bound on either side.

## Workloads

Both are generated in Lean (so the source file stays small at every size),
rendered at page width 40:

* `mkFlat s n` — one list of `n` symbol atoms, `(s a1 … a_{n-1})`. Output grows
  linearly with `n`.
* `mkNest s d` — a cons spine nested `d` deep, `(f (f … s))`. Under `grouped`,
  each level that breaks indents two columns further, so the **output itself**
  grows roughly quadratically in `d` (every line carries its indentation) — which
  is what makes the nested `grouped` cases the stress test. (This describes the
  *output size*; we do **not** infer a complexity class for kernel time from it.)

The head/leaf atom is a one-digit seed `s` used only to vary the term across
runtime iterations while keeping the output byte-identical.

## Provenance

Every row is from **one** run of this script (2026-12-01), Lean
`nightly-2026-11-05` (Lake 5.0.0), on an 8-core Linux sandbox, one sample per case:

```
lake build Silmaril.Formats.SExp.Pretty.Defs
python3 -I benchmarks/sexp-doc-pretty/bench.py --iters 300 --samples 1 \
    --flat 100 400 1000 --nest 40 80 150 --exact
```

The raw output is [`results-2026-12-01.tsv`](results-2026-12-01.tsv) (the one
kernel-timeout error line has its temporary path removed). `runtime_ns` is
nanoseconds per end-to-end render; `reduce_s` is the incremental kernel
proof-check wall time defined above; `bytes` is `String.length` of the output,
a character count that equals the byte count because the outputs are ASCII. Each
`lean` invocation pays a ~3.3 s start-up + import cost, which the paired
subtraction removes from `reduce_s`.

| shape | size | policy | out bytes | runtime µs/render (end-to-end) | kernel reduce (s) | reduce µs/byte | check |
|---|---:|---|---:|---:|---:|---:|---|
| flat | 100 | compact | 291 | 125.2 | 0.18 | — | ok |
| flat | 100 | grouped | 489 | 201.3 | 0.13 | — | ok |
| flat | 400 | compact | 1491 | 497.0 | 0.89 | 597 | ok |
| flat | 400 | grouped | 2289 | 830.0 | 1.37 | 597 | ok |
| flat | 1000 | compact | 3891 | 1280.3 | 3.19 | 819 | ok |
| flat | 1000 | grouped | 5889 | 2146.6 | 3.59 | 609 | ok |
| nest | 40 | compact | 161 | 114.2 | 0.30 | — | ok |
| nest | 40 | grouped | 1801 | 1167.7 | 4.86 | 2698 | ok |
| nest | 80 | compact | 321 | 230.5 | 1.04 | 3231 | ok |
| nest | 80 | grouped | 6801 | 4351.1 | 41.87 | 6156 | ok |
| nest | 150 | compact | 601 | 431.0 | 4.61 | 7668 | ok |
| nest | 150 | grouped | 23251 | 15216.1 | **(kernel) deterministic timeout** (~253 s wall) | — | timeout¹ |

Plus the exact-string kernel check (flat 100, grouped): `pretty 40 (grouped id e)
= ⟨runtime output⟩` by `decide +kernel`, reduce 0.17 s, **ok**.

`µs/byte` is left blank where `reduce` is sub-second (within the jitter noted
below). ¹ `nest 150 grouped`: the end-to-end runtime render (23 251-byte output)
completes in ~15 ms, but the `decide +kernel` runs past the kernel's own
deterministic timeout, so the kernel does **not** finish and the two evaluators
are not cross-checked — that non-completion is itself the result.

## Reading the numbers

* **Compiled rendering stays cheap**, microseconds to low milliseconds per
  end-to-end render across every case; `grouped` costs a little more than
  `compact` for the extra `Doc` nodes and the fit-tests.
* **The kernel proof-check is orders of magnitude more expensive** — seconds
  where runtime is sub-millisecond — and `reduce_s` scales with the number of
  output characters the kernel must build. On the flat workloads this is a
  near-constant ~0.6–0.8 **ms/byte** (i.e. ~600–800 µs/byte; see
  `reduce_us_per_byte`).
* **Nested `grouped` is the cliff.** Its output grows fast with depth, and the
  deepest case's `decide +kernel` runs past the kernel's own **deterministic
  timeout** while the compiled render of the identical document finishes in tens
  of microseconds. That non-completion is itself the result; we report the
  measured wall time and do not extrapolate a kernel-time complexity class.

## Scope and limits

* Atoms use the identity renderer `id`. The `String` entry points
  `renderCompact`/`renderGrouped` quote every atom with `SExpPrinter.quote`, whose
  `String.join` does not reduce in the kernel under the module system, so they
  cannot be `decide +kernel`-checked. `id` exercises the same `Doc` layout engine;
  only the per-atom text differs, and the proven law `renderCompact_eq` ties the
  quoted entry points to the audited `printSExp2`.
* `bytes` is `String.length` (a character count); the outputs are ASCII, so
  characters = bytes here.
* "runtime" is `lean --run` (compiled, interpreter-executed), not an `-O3` native
  binary, and is not claimed as a bound on either direction.
* Single machine, one sample per case, wall clock. The paired subtraction removes
  the fixed cost but not its run-to-run jitter (~0.1–0.3 s), so sub-second
  `reduce_s` figures are indicative, not precise; the large and timeout cases
  carry the argument.
* A targeted sample, not a matrix over widths or shapes; it contrasts
  kernel-proof-check vs runtime for these policies and workloads, not
  pretty-printers in general.
