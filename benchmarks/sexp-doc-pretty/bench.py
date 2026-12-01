#!/usr/bin/env python3
"""Kernel proof-checking vs compiled runtime for the S-expression print policies.

For each Lisp workload, policy and page width this script measures two ways of
evaluating `Silmaril.Formats.Wadler.Doc.pretty w (policy id e)` end-to-end:

* **runtime** — compiled evaluation via `lake env lean --run`, timing `R`
  in-process iterations of the *full* pipeline `(policy id e).pretty w |>.length`
  with `IO.monoNanosNow` (process start-up and import excluded). The workload `e`
  is rebuilt each iteration from an accumulator-dependent seed, so the compiler
  cannot hoist the loop-invariant document build out of the loop; the seed is one
  digit (0-9), so every iteration's output is byte-identical (length `n`) and
  `acc == n * R` confirms the build→render→length pipeline actually ran `R` times.
* **kernel** — the Lean kernel checking
  `example : (pretty w (policy id e)).length = L := by decide +kernel`. Reported
  as `reduce_s = kernel_s - null_s`: the wall clock of that one-example file minus
  an identical file whose only example is `True := trivial`. This is the
  *incremental* cost of the `decide +kernel` — the kernel reducing the whole
  pipeline (policy → `Doc` → `render` → `String.length`) and deciding the `Nat`
  equality, plus elaborating the decide term — **not** rendering in isolation.

`L` is the length the runtime produced, so a disagreement fails the kernel check:
the `ok` column is a real cross-check, not a tautology. `--exact` additionally
proves the exact-string equality `pretty … = ⟨runtime output⟩` for one case.

The two numbers describe different machines (compiled evaluation vs kernel
definitional reduction), so this is an **orders-of-magnitude contrast, not a
formal bound or a like-for-like ratio**.

Run from the repository root after `lake build Silmaril.Formats.SExp.Pretty.Defs`:

    python3 -I benchmarks/sexp-doc-pretty/bench.py --iters 300 --samples 1 \
        --flat 100 400 1000 --nest 40 80 150 --exact

Options: `--width W`, `--iters R`, `--samples S`, `--flat n ...`, `--nest d ...`,
`--exact`.

## Scope and limits

* Atoms use the identity renderer `id`. The `String` entry points
  `renderCompact`/`renderGrouped` quote atoms with `SExpPrinter.quote`, whose
  `String.join` does not reduce in the kernel under the module system, so they
  cannot be `decide +kernel`-checked; `id` exercises the same `Doc` layout engine.
* `bytes` is `String.length` of the output, i.e. a character count; the outputs
  are ASCII, so characters = bytes here.
* "runtime" is `lean --run` (compiled, interpreter-executed), **not** an `-O3`
  native binary, and is not claimed as a bound on either side.
* Single machine, `min` over `--samples` samples, wall clock. The paired
  subtraction cancels the fixed start-up/import cost but not its run-to-run
  jitter (~0.1-0.3 s), so sub-second `reduce_s` figures are indicative only.
* Output size grows with workload size (quadratically in depth for nested
  `grouped`); the table reports measured kernel wall time, and does **not** assert
  a complexity class for kernel reduction.
"""
import argparse, os, re, subprocess, tempfile, time

PRELUDE = r"""import Silmaril.Formats.SExp.Pretty.Defs
open Silmaril.Formats
open Silmaril.Formats.SExpPretty
open Silmaril.Formats.Wadler (Doc)
private def L : List (SExp2 String) → SExp2 String
  | [] => .nil
  | x :: xs => .cons x (L xs)
/-- `(s a1 … a_{n-1})`: `n` symbol atoms; the head is the one-digit seed `s % 10`,
so distinct seeds give byte-identical output from distinct terms (so a runtime
loop over seeds renders a constant length yet cannot be hoisted). -/
def mkFlat (s n : Nat) : SExp2 String :=
  .cons (.atom (toString (s % 10)))
    ((List.range (n - 1)).foldr (fun i acc => .cons (.atom (toString (i + 1))) acc) .nil)
/-- `(f (f … s))`: a cons spine nested `d` deep whose innermost leaf is the
one-digit seed `s % 10`; distinct seeds give byte-identical output. -/
def mkNest (s : Nat) : Nat → SExp2 String
  | 0 => .atom (toString (s % 10))
  | d + 1 => L [.atom "f", mkNest s d]
"""

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def run(src, args, wall=None):
    """Write src to a temp file and `lake env lean` it; return (wall_s, result).

    `wall` (seconds) caps the invocation with `timeout`; a kernel case that runs
    past the kernel's own deterministic timeout is reported from its exit status.
    """
    fd, path = tempfile.mkstemp(suffix=".lean", prefix="sexp_bench_")
    with os.fdopen(fd, "w") as h:
        h.write(src)
    cmd = (["timeout", str(wall)] if wall else []) + ["lake", "env", "lean", *args, path]
    try:
        s = time.time()
        r = subprocess.run(cmd, capture_output=True, text=True, cwd=ROOT)
        return time.time() - s, r
    finally:
        os.remove(path)


def runtime(gen, size, policy, w, iters):
    """Time the end-to-end `(policy id e).pretty w |>.length`, `e` rebuilt per
    iteration from an acc-dependent seed so the build is executed, not hoisted."""
    src = PRELUDE + f"""
def mk (s : Nat) : SExp2 String := {gen} s {size}
def wl : SExp2 String := mk 0
def main : IO Unit := do
  let n := (Doc.pretty {w} ({policy} id wl)).length
  let t0 ← IO.monoNanosNow
  let mut acc := 0
  for _ in [0:{iters}] do
    acc := acc + (Doc.pretty {w} ({policy} id (mk (acc % 7)))).length
  let t1 ← IO.monoNanosNow
  if acc == n * {iters} then IO.println s!"len={{n}} ns={{(t1 - t0) / {iters}}}"
  else IO.println s!"MISMATCH acc={{acc}} n={{n}}"
"""
    _, r = run(src, ["--run"])
    m = re.search(r"len=(\d+) ns=(\d+)", r.stdout)
    if not m:
        return None, None, (r.stdout + r.stderr).strip()[:200]
    return int(m.group(1)), int(m.group(2)), None


def best_run(src, samples):
    best, r = None, None
    for _ in range(samples):
        t, r = run(src, [], wall=300)
        best = t if best is None else min(best, t)
        if r.returncode != 0:
            break
    return best, r


def kernel(gen, size, policy, w, length, samples, exact_output=None):
    """Return (check_wall, null_wall, reduction, status).

    `reduction = check_wall - null_wall` is the incremental wall cost of the
    `decide +kernel` over a trivial example that shares the imports and `wl`
    definition: the kernel reduction of the whole build→render→length pipeline
    plus the equality decision, and the decide term's elaboration.
    """
    wl = f"{gen} 0 {size}"
    if exact_output is None:
        check = f"example : (Doc.pretty {w} ({policy} id wl)).length = {length} := by decide +kernel"
    else:
        lit = '"' + exact_output.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n") + '"'
        check = f"example : Doc.pretty {w} ({policy} id wl) = {lit} := by decide +kernel"
    head = PRELUDE + f"\ndef wl : SExp2 String := {wl}\nset_option maxRecDepth 1000000 in\n"
    t_null, _ = best_run(head + "example : True := trivial\n", samples)
    t_chk, r = best_run(head + check + "\n", samples)
    if r.returncode != 0:
        msg = (r.stdout + r.stderr).strip()
        if r.returncode == 124 and not msg:
            msg = "wall timeout (>300s)"
        return t_chk, t_null, max(t_chk - t_null, 0.0), msg[:120].replace("\t", " ")
    return t_chk, t_null, t_chk - t_null, "ok"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--width", type=int, default=40)
    ap.add_argument("--iters", type=int, default=300)
    ap.add_argument("--samples", type=int, default=1)
    ap.add_argument("--flat", type=int, nargs="*", default=[100, 400, 1000])
    ap.add_argument("--nest", type=int, nargs="*", default=[40, 80, 150])
    ap.add_argument("--exact", action="store_true",
                    help="also prove exact-string equality for the smallest flat case")
    a = ap.parse_args()

    print(f"# width={a.width} iters={a.iters} samples={a.samples}")
    print("# runtime_ns: compiled (lean --run) ns per END-TO-END render — build the Doc")
    print("#   from the workload, render, String.length; input varies per iteration")
    print("#   (acc-dependent seed) so the build is not hoisted. Not -O3, not a bound.")
    print("# reduce_s = kernel_s - null_s: incremental wall of the `decide +kernel` file")
    print("#   over an identical trivial-example file; the kernel reducing")
    print("#   policy->Doc->render->String.length and the Nat equality, plus elaboration.")
    print("# bytes = String.length of output = byte count (ASCII). Sub-second reduce_s is")
    print("#   within jitter. reduce_us_per_byte = reduce_s*1e6/bytes (µs/byte).\n")
    print("shape\tsize\tpolicy\tbytes\truntime_ns\tkernel_s\tnull_s\treduce_s\treduce_us_per_byte\tok")
    cases = [("flat", n, "mkFlat", n) for n in a.flat] + \
            [("nest", d, "mkNest", d) for d in a.nest]
    for shape, size, gen, arg in cases:
        for policy in ("compact", "grouped"):
            length, ns, err = runtime(gen, arg, policy, a.width, a.iters)
            if length is None:
                print(f"{shape}\t{size}\t{policy}\truntime-error: {err}")
                continue
            chk, null, red, status = kernel(gen, arg, policy, a.width, length, a.samples)
            ub = (red * 1e6 / length) if length else 0.0
            print(f"{shape}\t{size}\t{policy}\t{length}\t{ns}\t{chk:.2f}\t{null:.2f}\t{red:.2f}"
                  f"\t{ub:.1f}\t{status}", flush=True)

    if a.exact:
        n = min(a.flat)
        length, ns, err = runtime("mkFlat", n, "grouped", a.width, a.iters)
        rt = run(PRELUDE + f"\ndef wl : SExp2 String := mkFlat 0 {n}\n"
                 f"def main : IO Unit := IO.println (Doc.pretty {a.width} (grouped id wl))\n",
                 ["--run"])[1].stdout
        chk, null, red, status = kernel("mkFlat", n, "grouped", a.width, length, a.samples,
                                        exact_output=rt.rstrip("\n"))
        print(f"\n# exact-string kernel check, flat {n}, grouped, width {a.width}: "
              f"kernel {chk:.2f}s, reduce {red:.2f}s, {status}")


if __name__ == "__main__":
    main()
