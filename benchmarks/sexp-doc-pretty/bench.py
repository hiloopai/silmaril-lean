#!/usr/bin/env python3
"""Kernel reduction vs compiled runtime for the S-expression printing policies.

For each Lisp workload, policy and page width this script measures two ways of
evaluating the *same* `Silmaril.Formats.Wadler.Doc.pretty w (policy id e)`:

* **runtime** — compiled evaluation via `lake env lean --run`, timing `R`
  in-process renders with `IO.monoNanosNow` (excludes process start-up / import);
* **kernel** — the Lean kernel's definitional reduction while checking
  `example : (pretty w (policy id e)).length = L := by decide +kernel`, timed as
  the wall clock of `lake env lean` on that one file. `baseline` is the same wall
  clock for an import-only file, i.e. the fixed start-up + import cost to
  subtract for the net kernel-reduction time.

The length `L` fed to the kernel is the length the runtime produced, so a
disagreement between the two evaluators fails the kernel check: the `ok` column
is a real equality cross-check, not a tautology. One representative case
(`--exact`) additionally proves the *exact string* equality `pretty … = <runtime
output>` by `decide +kernel`.

Run from the repository root after `lake build Silmaril.Formats.SExp.Pretty.Defs`:

    python3 -I benchmarks/sexp-doc-pretty/bench.py

Options: `--width W`, `--iters R`, `--flat n ...`, `--nest d ...`, `--exact`.

## Scope and limits

* Atoms use the identity renderer `id`. The `String` entry points
  `renderCompact`/`renderGrouped` quote atoms with `SExpPrinter.quote`, whose
  `String.join` does not reduce in the kernel under the module system, so they
  cannot be `decide +kernel`-checked; `id` exercises the same `Doc` layout engine.
* "runtime" is `lean --run` (compiled, interpreter-executed), not an `-O3`
  native binary; it is a lower bound on how fast compiled code renders.
* Single machine, `min` over `--samples` samples; times are wall clock.
"""
import argparse, os, re, subprocess, sys, tempfile, time

PRELUDE = r"""import Silmaril.Formats.SExp.Pretty.Defs
open Silmaril.Formats
open Silmaril.Formats.SExpPretty
open Silmaril.Formats.Wadler (Doc)
private def L : List (SExp2 String) → SExp2 String
  | [] => .nil
  | x :: xs => .cons x (L xs)
/-- `(a0 a1 … a_{n-1})`: one list of `n` symbol atoms. -/
def mkFlat (n : Nat) : SExp2 String :=
  (List.range n).foldr (fun i acc => .cons (.atom (toString i)) acc) .nil
/-- `(f (f … x))`: a cons spine nested `d` deep. -/
def mkNest : Nat → SExp2 String
  | 0 => .atom "x"
  | d + 1 => L [.atom "f", mkNest d]
"""

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def run(src, args, wall=None):
    """Write src to a temp file under the repo and `lake env lean` it.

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


def runtime(expr, policy, w, iters):
    src = PRELUDE + f"""
def wl : SExp2 String := {expr}
def main : IO Unit := do
  let d := {policy} id wl
  let n := (Doc.pretty {w} d).length
  let t0 ← IO.monoNanosNow
  let mut acc := 0
  for _ in [0:{iters}] do acc := acc + (Doc.pretty {w} d).length
  let t1 ← IO.monoNanosNow
  if acc == n * {iters} then
    IO.println s!"len={{n}} ns={{(t1 - t0) / {iters}}}"
  else IO.println "MISMATCH"
"""
    _, r = run(src, ["--run"])
    m = re.search(r"len=(\d+) ns=(\d+)", r.stdout)
    if not m:
        return None, None, (r.stdout + r.stderr).strip()[:160]
    return int(m.group(1)), int(m.group(2)), None


def best_run(src, samples):
    best, r = None, None
    for _ in range(samples):
        t, r = run(src, [], wall=300)
        best = t if best is None else min(best, t)
        if r.returncode != 0:
            break
    return best, r


def kernel(expr, policy, w, length, samples, exact_output=None):
    """Return (check_wall, null_wall, reduction, status).

    `reduction = check_wall - null_wall` isolates the kernel's reduction of the
    `decide +kernel` from the shared start-up, import and `wl` construction: the
    `null` file is identical but for a trivial `example`. Both wall clocks are the
    `min` over `samples` of back-to-back runs, so the subtraction cancels the
    (run-to-run variable) fixed cost rather than a separately measured baseline.
    """
    if exact_output is None:
        check = f"example : (Doc.pretty {w} ({policy} id wl)).length = {length} := by decide +kernel"
    else:
        lit = '"' + exact_output.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n") + '"'
        check = f"example : Doc.pretty {w} ({policy} id wl) = {lit} := by decide +kernel"
    head = PRELUDE + f"\ndef wl : SExp2 String := {expr}\nset_option maxRecDepth 1000000 in\n"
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
    ap.add_argument("--iters", type=int, default=200)
    ap.add_argument("--samples", type=int, default=2)
    ap.add_argument("--flat", type=int, nargs="*", default=[100, 400, 1000])
    ap.add_argument("--nest", type=int, nargs="*", default=[50, 150, 400])
    ap.add_argument("--exact", action="store_true",
                    help="also prove exact-string equality for the smallest flat case")
    a = ap.parse_args()

    print(f"# width={a.width} iters={a.iters} samples={a.samples}")
    print("# runtime_ns: compiled ns per render (lean --run). "
          "reduce_s = kernel_s - null_s: wall of the decide file minus an "
          "identical trivial file, i.e. kernel reduction only.\n")
    print("shape\tsize\tpolicy\tbytes\truntime_ns\tkernel_s\tnull_s\treduce_s\treduce_us_per_byte\tok")
    cases = [("flat", n, f"mkFlat {n}") for n in a.flat] + \
            [("nest", d, f"mkNest {d}") for d in a.nest]
    for shape, size, expr in cases:
        for policy in ("compact", "grouped"):
            length, ns, err = runtime(expr, policy, a.width, a.iters)
            if length is None:
                print(f"{shape}\t{size}\t{policy}\truntime-error: {err}")
                continue
            chk, null, red, status = kernel(expr, policy, a.width, length, a.samples)
            ub = (red * 1e6 / length) if length else 0.0
            print(f"{shape}\t{size}\t{policy}\t{length}\t{ns}\t{chk:.2f}\t{null:.2f}\t{red:.2f}"
                  f"\t{ub:.2f}\t{status}", flush=True)

    if a.exact:
        n = min(a.flat)
        expr = f"mkFlat {n}"
        length, ns, err = runtime(expr, "grouped", a.width, a.iters)
        rt = run(PRELUDE + f'\ndef wl : SExp2 String := {expr}\n'
                 f'def main : IO Unit := IO.println (Doc.pretty {a.width} (grouped id wl))\n',
                 ["--run"])[1].stdout
        chk, null, red, status = kernel(expr, "grouped", a.width, length, a.samples,
                                         exact_output=rt.rstrip("\n"))
        print(f"\n# exact-string kernel check, flat {n}, grouped, width {a.width}: "
              f"kernel {chk:.2f}s, reduce {red:.2f}s, {status}")


if __name__ == "__main__":
    main()
