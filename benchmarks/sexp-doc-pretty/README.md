# S-expression pretty-printing: kernel reduction vs compiled runtime

`bench.py` evaluates the *same* render, `Silmaril.Formats.Wadler.Doc.pretty w (policy id e)`,
two ways on a set of Lisp workloads, for the two policies of
[`Silmaril.Formats.SExp.Pretty`](../../Silmaril/Formats/SExp/Pretty/Defs.lean)
(`compact`, `grouped`) built on the Wadler-style document renderer:

* **runtime** — compiled evaluation via `lake env lean --run`, timing `R` in-process
  renders with `IO.monoNanosNow` (so the number excludes process start-up and import);
* **kernel** — the Lean kernel's *definitional reduction* while checking
  `example : (pretty w (policy id e)).length = L := by decide +kernel`.

The two are made comparable with a paired measurement. For each case the script runs
two one-example files that are identical except for the example: the real
`decide +kernel` check, and a trivial `example : True := trivial`. Both import the
module and build the workload term `wl`, so the difference of their wall-clock times,
`reduce_s = kernel_s − null_s`, is the kernel reduction alone, with start-up, import and
term construction cancelled. The length `L` handed to the kernel is the length the
runtime produced, so the `ok` column is a genuine equality cross-check between the two
evaluators, not a tautology; the trailing `# exact-string` line additionally proves the
full-string equality `pretty … = ⟨runtime output⟩` by `decide +kernel` for one case.

## Workloads

Both are generated in Lean (so the source file stays small at every size), rendered at
page width 40:

* `flat n` — one list of `n` symbol atoms, `(0 1 … n-1)`. Output grows linearly with `n`.
* `mkNest d` — a cons spine nested `d` deep, `(f (f … x))`. Under `grouped` each level
  that breaks indents two columns further, so the **output itself** grows roughly
  quadratically in `d` (every line carries its indentation), which is what makes the
  nested `grouped` cases the stress test.

## Provenance

Every row is from **one** run of this script (2026-12-01), Lean
`nightly-2026-11-05` (Lake 5.0.0), on an 8-core Linux sandbox, one sample per case:

```
lake build Silmaril.Formats.SExp.Pretty.Defs
python3 -I benchmarks/sexp-doc-pretty/bench.py --flat 100 400 1000 --nest 40 80 150 --exact
```

The raw output is [`results-2026-12-01.tsv`](results-2026-12-01.tsv) (the one kernel-timeout
error line has its temporary path removed). Times are wall clock; `runtime_ns` is
nanoseconds per render, `reduce_s` is seconds of kernel reduction. The sandbox's Lake
project has the full Mathlib/CSLib closure, so every `lean` invocation pays a ~3.3 s
start-up + import cost — this is exactly the quantity the paired subtraction removes.

| shape | size | policy | out bytes | runtime µs/render | kernel reduce (s) | kernel µs/byte | check |
|---|---:|---|---:|---:|---:|---:|---|
| flat | 100 | compact | 291 | 2.3 | 0.31 | — | ok |
| flat | 100 | grouped | 489 | 2.7 | 0.07 | — | ok |
| flat | 400 | compact | 1491 | 6.6 | 1.04 | 0.70 | ok |
| flat | 400 | grouped | 2289 | 7.8 | 1.19 | 0.52 | ok |
| flat | 1000 | compact | 3891 | 15.7 | 3.03 | 0.78 | ok |
| flat | 1000 | grouped | 5889 | 18.5 | 3.60 | 0.61 | ok |
| nest | 40 | compact | 161 | 2.2 | 0.36 | — | ok |
| nest | 40 | grouped | 1801 | 6.2 | 4.22 | 2.35 | ok |
| nest | 80 | compact | 321 | 3.8 | 0.97 | — | ok |
| nest | 80 | grouped | 6801 | 19.7 | 40.16 | 5.91 | ok |
| nest | 150 | compact | 601 | 5.8 | 4.03 | 6.71 | ok |
| nest | 150 | grouped | 23251 | 62.6 | **(kernel) deterministic timeout** (~232 s wall) | — | timeout¹ |

Plus the exact-string kernel check (flat 100, grouped): `pretty 40 (grouped id e)
= ⟨runtime output⟩` by `decide +kernel`, reduce 0.21 s, **ok**.

¹ `nest 150 grouped`: the runtime render (and its 23 251-byte output length)
completes in ~63 µs, but the `decide +kernel` of that length runs past the
kernel's own deterministic timeout, so here the kernel does **not** finish and the
two evaluators are not cross-checked — that non-completion is itself the result.
The `µs/byte` cells are blank where `reduce` is sub-second, as it is then within
the jitter noted below.

## Reading the numbers

* **Compiled rendering is cheap and both policies are close.** A render costs single-digit
  to low-tens of microseconds across every case; `grouped` adds a little over `compact`
  for the extra `Doc` nodes and the fit-tests.
* **Kernel reduction is many orders of magnitude slower** — seconds where runtime is
  microseconds — and scales with the number of output characters the kernel must build
  (`reduce_us_per_byte`). On the flat workloads this is a near-constant ~0.6–0.8 µs/byte;
  the renderer's structural recursion reduces predictably in the kernel.
* **Nested `grouped` is the cliff.** Because its output size grows quadratically with
  depth, kernel reduction cost does too, and the deepest case hits the kernel's own
  **deterministic timeout** while the compiled render of the identical document finishes in
  tens of microseconds. This is the headline apples-to-apples contrast: the same policy on
  the same input is routine at runtime and infeasible in the kernel once the output is large.

## Scope and limits

* Atoms use the identity renderer `id`. The `String` entry points
  `renderCompact`/`renderGrouped` quote every atom with `SExpPrinter.quote`, whose
  `String.join` does not reduce in the kernel under the module system, so they cannot be
  `decide +kernel`-checked. `id` exercises the same `Doc` layout engine; only the per-atom
  text differs, and the proven law `renderCompact_eq` ties the quoted entry points to the
  audited `printSExp2`.
* "runtime" is `lean --run` (compiled, interpreter-executed), **not** an `-O3` native
  binary; it is an upper bound on render time, so the kernel/runtime ratio is a lower bound.
* Single machine, one sample per case (paired), wall clock. The paired subtraction removes
  the fixed cost but not its run-to-run jitter (~0.1–0.3 s), so sub-second `reduce_s`
  figures are indicative, not precise; the large and timeout cases carry the argument.
* A targeted sample, not a matrix over widths or shapes; it ranks kernel-vs-runtime for
  these policies and workloads, not pretty-printers in general.
