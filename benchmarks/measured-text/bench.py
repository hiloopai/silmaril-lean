#!/usr/bin/env python3
"""Measured-text benchmark: kernel reduction and a separate compiled comparator (README.md).

Run from the repository root after building the imports (see README.md):

    python3 -I benchmarks/measured-text/bench.py kernel [--lines 32,128,512] [--runs 3]
    python3 -I benchmarks/measured-text/bench.py native [--lines 1000,10000,100000] [--runs 3]
    python3 -I benchmarks/measured-text/bench.py corpus --lines 32   # print the corpus bytes

`kernel` writes one Lean file per (mode, representation, query, size): the shared definitions
of Queries.lean, the input (a KBytes source or a prebuilt representation), then a trivial
baseline check and the same `query = expected` check twice. Each check is one `addDecl` of a
`decide` proof, timed around the kernel alone. Expected values come from the Python model
below, so a wrong answer fails the case instead of timing it.
`native` compiles Queries.lean with Native.lean once and times the same queries in compiled
code. The two modes are never mixed in one table.
"""
from pathlib import Path
import argparse
import csv
import os
import re
import signal
import statistics
import subprocess
import sys
import tempfile
import threading
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
REPS = ["flat", "lines", "chunks", "ktokLines", "listKtok", "ktokKtok", "klbytes", "kwbytes"]
TYPES = dict(flat="Bytes", lines="List Bytes", chunks="List (List Bytes)",
             ktokLines="KTokens Bytes", listKtok="List (KTokens UInt8)",
             ktokKtok="KTokens (KTokens UInt8)", klbytes="KLBytes", kwbytes="KWBytes")
QUERIES = ["counts", "line", "edit", "join", "joinCounts"]
CHUNK = 4096  # KBytes leaf size of the source literal (as `include_bytes`)
WIDTH = 8     # MeasuredText.chunkWidth
INSERT = b" Q "
SPACE = b" \t\n\v\f\r"

HARNESS = r"""
open Lean Elab Term Meta in
elab "#kernel_time " claim:term : command => Command.liftTermElabM do
  let proposition ← elabType claim
  Term.synthesizeSyntheticMVarsNoPostponing
  let proposition ← instantiateMVars proposition
  let inst ← instantiateMVars (← synthInstance (mkApp (Lean.mkConst ``Decidable) proposition))
  let proof := mkApp3 (Lean.mkConst ``of_decide_eq_true) proposition inst
    (mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
  let name ← mkFreshUserName `bench
  let start ← IO.monoNanosNow
  addDecl (.thmDecl { name, levelParams := [], type := proposition, value := proof })
  let elapsed := (← IO.monoNanosNow) - start
  logInfo m!"KERNEL_MS {elapsed.toFloat / 1e6}"

-- Add `name : lhs = rhs` proved by `Eq.refl lhs`, checked by the kernel alone (setup).
open Lean Elab Term Meta in
elab "#kernel_refl " name:ident " : " claim:term : command => Command.liftTermElabM do
  let type ← elabType claim
  Term.synthesizeSyntheticMVarsNoPostponing
  let type ← instantiateMVars type
  let some (α, lhs, _) := type.eq? | throwError "expected an equation"
  let value := mkApp2 (Lean.mkConst ``Eq.refl [← getLevel α]) α lhs
  addDecl (.thmDecl { name := name.getId, levelParams := [], type, value })
"""

# --- corpus and reference model ----------------------------------------------------------

VOCAB = [b"alpha", b"beta", b"gamma", b"delta", b"epsilon", b"zeta", b"eta", b"theta",
         b"iota", b"kappa", b"lambda", b"mu"]


def corpus(lines):
    """JSONL-like logical lines, LF-terminated, deterministic."""
    out, state = [], 12345
    for i in range(lines):
        state = (state * 1103515245 + 12345) % (1 << 31)
        words = b" ".join(VOCAB[(state >> (4 * j)) % len(VOCAB)] for j in range(1 + state % 5))
        out.append(b'{"id": %d, "user": "u%d", "msg": "%s", "ok": %s}\n'
                   % (i, state % 97, words, b"true" if state & 1 else b"false"))
    return b"".join(out)


def words(bs):
    return len(bs.split())  # bytes.split() splits on exactly SPACE


def counts(bs):
    return (len(bs), bs.count(b"\n"), words(bs))


def logical_lines(bs):
    parts = bs.split(b"\n")
    return [p + b"\n" for p in parts[:-1]] + [parts[-1]]


def workload(n):
    """The inputs and expected answers for `n` corpus lines."""
    data = corpus(n)
    lines = logical_lines(data)
    look = (3 * n) // 4                      # late line lookup
    edit = n // 2                            # insert after the first byte of the message
    col = lines[edit].index(b'"msg": "') + 9
    split = n // 3                           # split after the first byte of a word
    cut = sum(map(len, lines[:split])) + lines[split].index(b'"msg": "') + 9
    assert lines[edit][col - 1] not in SPACE and lines[edit][col] not in SPACE
    assert data[cut - 1] not in SPACE and data[cut] not in SPACE
    edited = lines[edit][:col] + INSERT + lines[edit][col:]
    edited_all = b"".join(lines[:edit] + [edited] + lines[edit + 1:])
    return dict(
        data=data, a=data[:cut], b=data[cut:], look=look, edit=edit, col=col, split=split,
        expect=dict(
            counts=counts(data),
            line=lines[look],
            edit=(counts(edited_all), edited),
            join=(counts(data), lines[split])))


# --- Lean literals -----------------------------------------------------------------------

def lbytes(bs):
    return "[" + ",".join(map(str, bs)) + "]"


def lcounts(c):
    return f"({c[0]}, {c[1]}, {c[2]})"


def kbytes(bs):
    """The canonical left-balanced KBytes tree with CHUNK-byte leaves (KBytes.canon)."""
    n = len(bs)
    if n <= CHUNK:
        return f"(.leaf {n} 0x{int.from_bytes(bs, 'little'):x})"
    k = (n + CHUNK - 1) // CHUNK
    p = (1 << ((k - 1).bit_length() - 1)) * CHUNK
    return f"(.node {n} {kbytes(bs[:p])} {kbytes(bs[p:])})"


def tree(values):
    """The canonical `Seq .left` tree of `values` (Lean strings); checked by `#kernel_refl`."""
    def go(start, count):
        if not count:
            return ".empty"
        left = (1 << ((count + 1).bit_length() - 1)) - 1
        if left == count:
            left //= 2
        mid = start + left
        return f"(.node {count} {go(start, left)} {values[mid]} {go(mid + 1, count - left - 1)})"
    return go(0, len(values))


class Emit:
    """Accumulates prebuilt declarations; `seq` returns the name of a checked `KTokens`."""

    def __init__(self):
        self.decls, self.fresh = [], 0

    def seq(self, ty, values):
        self.fresh += 1
        name = f"seq{self.fresh}"
        self.decls.append(f"def {name}Tree : Tree ({ty}) := {tree(values)}\n"
                          f"#kernel_refl {name}Canon : {name}Tree = "
                          f"Tree.ofListOn .left ({name}Tree.toListOn .left)\n"
                          f"def {name} : KTokens ({ty}) := ⟨{name}Tree, {name}Canon⟩\n")
        return name

    def klbytes(self, name, bs):
        self.decls.append(
            f"def {name}Src : KBytes := {kbytes(bs)}\n"
            f"#kernel_refl {name}Wf : {name}Src.wf = true\n"
            f"#kernel_refl {name}Lf : ({bs.count(10)} : Nat) = {name}Src.toList.count 0x0A\n"
            f"def {name}KL : KLBytes := ⟨{name}Src, {name}Wf, {bs.count(10)}, {name}Lf⟩\n")
        return f"{name}KL"

    def prebuilt(self, rep, name, bs):
        """Declare `name : σ` holding `bs` in representation `rep`, every cache a numeral."""
        lines = logical_lines(bs)
        chunked = [[l[i:i + WIDTH] for i in range(0, len(l), WIDTH)] for l in lines]
        if rep == "flat":
            value = lbytes(bs)
        elif rep == "lines":
            value = "[" + ",".join(map(lbytes, lines)) + "]"
        elif rep == "chunks":
            value = "[" + ",".join("[" + ",".join(map(lbytes, c)) + "]" for c in chunked) + "]"
        elif rep == "ktokLines":
            value = self.seq("List UInt8", [lbytes(l) for l in lines])
        elif rep == "listKtok":
            value = "[" + ",".join(self.seq("UInt8", list(map(str, l))) for l in lines) + "]"
        elif rep == "ktokKtok":
            value = self.seq("KTokens UInt8", [self.seq("UInt8", list(map(str, l))) for l in lines])
        elif rep == "klbytes":
            value = self.klbytes(name, bs)
        elif rep == "kwbytes":
            kl = self.klbytes(name, bs)
            sw = "true" if bs[:1] and bs[0] not in SPACE else "false"
            ew = "true" if bs[-1:] and bs[-1] not in SPACE else "false"
            pre = f"{kl}.toBytes.toList"
            self.decls.append(
                f"#kernel_refl {name}W : ({words(bs)} : Nat) = ByteText.wordCount {pre}\n"
                f"#kernel_refl {name}S : {sw} = ByteText.startsWord {pre}\n"
                f"#kernel_refl {name}E : {ew} = ByteText.endsWord {pre}\n")
            value = f"⟨{kl}, {words(bs)}, {sw}, {ew}, {name}W, {name}S, {name}E⟩"
        self.decls.append(f"def {name} : {TYPES[rep]} := {value}\n")


def definitions(module=False):
    """Queries.lean up to its examples; a plain (non-`module`) file unless `module`."""
    text = (HERE / "Queries.lean").read_text(encoding="utf-8").split("-- END DEFINITIONS")[0]
    if module:
        return text
    text = re.sub(r"^module\n", "", text)
    text = text.replace("public import", "import").replace("@[expose] public section\n", "")
    return text


def case_source(mode, rep, query, w):
    head = definitions().replace("import Silmaril", "import Lean.Elab.Command\nimport Silmaril", 1)
    head += HARNESS + "\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
    head += "open Silmaril Silmaril.ChunkSeq.Balanced MeasuredText\n"
    emit = Emit()
    if mode == "build":
        def src(name, bs):
            emit.decls.append(f"def {name} : KBytes := {kbytes(bs)}\n"
                              f"#kernel_refl {name}Wf : {name}.wf = true\n")
            return f"({rep}.ofBytes {name} {name}Wf)"
    else:
        def src(name, bs):
            emit.prebuilt(rep, name, bs)
            return name
    e = w["expect"]
    if query == "decode":      # build-mode baseline: decode the source to a byte list
        claim = f"(src.toList.length = {len(w['data'])})"
        src("src", w["data"])
    elif query == "counts":
        claim = f"{rep}.counts {src('src', w['data'])} = {lcounts(e['counts'])}"
    elif query == "line":
        claim = f"{rep}.line? {src('src', w['data'])} {w['look']} = some {lbytes(e['line'])}"
    elif query == "edit":
        c, l = e["edit"]
        claim = (f"{rep}.editQuery {src('src', w['data'])} {w['edit']} {w['col']} "
                 f"{lbytes(INSERT)} = ({lcounts(c)}, some {lbytes(l)})")
    elif query == "join":
        c, l = e["join"]
        claim = (f"{rep}.joinQuery {src('a', w['a'])} {src('b', w['b'])} {w['split']} = "
                 f"({lcounts(c)}, some {lbytes(l)})")
    elif query == "joinCounts":
        claim = (f"{rep}.counts ({rep}.join {src('a', w['a'])} {src('b', w['b'])}) = "
                 f"{lcounts(e['counts'])}")
    checks = f"#kernel_time 1 = 1\n#kernel_time {claim}\n#kernel_time {claim}\n"
    return head + "".join(emit.decls) + checks


def measured(cmd, seconds):
    """Run `cmd`, killing its process group after `seconds`; return (code, out, wall, rss KiB).

    The exit code is 124 on timeout, as with timeout(1). Peak RSS comes from wait4 and covers
    the process and the descendants it waited for (here `lake env` and `lean`)."""
    start = time.monotonic()
    proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, cwd=ROOT,
                            start_new_session=True)
    out = []
    reader = threading.Thread(target=lambda: out.append(proc.stdout.read()))
    reader.start()
    while True:
        pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
        if pid:
            break
        if time.monotonic() - start > seconds:
            os.killpg(proc.pid, signal.SIGKILL)
            pid, status, usage = os.wait4(proc.pid, 0)
            status = 124 << 8
            break
        time.sleep(0.01)
    wall = time.monotonic() - start
    reader.join()
    code = os.waitstatus_to_exitcode(status) if status != 124 << 8 else 124
    return code, out[0].decode(errors="replace"), wall, usage.ru_maxrss


def run_lean(path, seconds):
    return measured(["lake", "env", "lean", "-j1", "-s32768", "-M8192", str(path)], seconds)


def kernel(options):
    print("mode,rep,query,lines,bytes,run,status,baseline_ms,first_ms,second_ms,wall_s,max_rss_kib",
          flush=True)
    cases = [(m, r, q) for m in options.modes.split(",") for q in options.queries.split(",")
             for r in options.reps.split(",")]
    if "build" in options.modes.split(","):
        cases = [("build", "flat", "decode")] + cases
    with tempfile.TemporaryDirectory() as scratch:
        target = Path(scratch, "MeasuredTextCase.lean")
        for n in map(int, options.lines.split(",")):
            w = workload(n)
            for mode, rep, query in cases:
                target.write_text(case_source(mode, rep, query, w), encoding="utf-8")
                if options.keep:
                    Path(options.keep).mkdir(parents=True, exist_ok=True)
                    Path(options.keep, f"{mode}-{rep}-{query}-{n}.lean").write_text(
                        target.read_text(encoding="utf-8"), encoding="utf-8")
                for run in range(options.runs):
                    code, out, wall, rss = run_lean(target, options.seconds)
                    ms = re.findall(r"KERNEL_MS ([\d.]+)", out)
                    if code == 0 and len(ms) == 3:
                        status = "ok"
                    elif code == 124:
                        status = "timeout"
                    else:
                        found = re.search(r"(deep recursion|maximum recursion|stack overflow|"
                                          r"out of memory|decide failed|evaluates to false|"
                                          r"heartbeats)", out)
                        status = found.group(1).replace(" ", "-") if found else "error"
                        print(f"{mode},{rep},{query},{n}: {out[:2000]}", file=sys.stderr)
                    ms += [""] * (3 - len(ms))
                    print(f"{mode},{rep},{query},{n},{len(w['data'])},{run + 1},{status},"
                          f"{ms[0]},{ms[1]},{ms[2]},{wall:.2f},{rss}", flush=True)
                    if status != "ok":
                        break


def ir_closure():
    """The C files of every Silmaril module that Queries.lean imports, transitively."""
    seen, todo = set(), ["Silmaril.Prelude.KWBytes.Thms", "Silmaril.Prelude.Tokens.Thms"]
    while todo:
        mod = todo.pop()
        if mod in seen or not mod.startswith("Silmaril."):
            continue
        seen.add(mod)
        src = ROOT / (mod.replace(".", "/") + ".lean")
        todo += re.findall(r"^(?:public )?(?:meta )?import (\S+)", src.read_text(), re.M)
    return [str(ROOT / ".lake/build/ir" / (m.replace(".", "/") + ".c")) for m in sorted(seen)]


def native(options):
    with tempfile.TemporaryDirectory() as scratch:
        source, c, exe = (Path(scratch, n) for n in ("MeasuredTextNative.lean", "native.c", "native"))
        source.write_text(definitions(module=True) + (HERE / "Native.lean").read_text(encoding="utf-8"),
                          encoding="utf-8")
        subprocess.run(["lake", "env", "lean", f"--root={scratch}", "-c", str(c), str(source)], check=True, cwd=ROOT)
        subprocess.run(["lake", "env", "leanc", "-O3", "-o", str(exe), str(c), *ir_closure()],
                       check=True, cwd=ROOT)
        print("rep,query,lines,bytes,run,build_ns,query_ns,max_rss_kib,result", flush=True)
        for n in map(int, options.lines.split(",")):
            w = workload(n)
            for name, bs in (("data", w["data"]), ("a", w["a"]), ("b", w["b"])):
                Path(scratch, name).write_bytes(bs)
            for query in options.queries.split(","):
                for rep in options.reps.split(","):
                    for run in range(options.runs):
                        args = [rep, query, str(Path(scratch, "data")), str(Path(scratch, "a")),
                                str(Path(scratch, "b")), str(w["look"]), str(w["edit"]),
                                str(w["col"]), str(w["split"])]
                        code, out, _, rss = measured([str(exe), *args], options.seconds)
                        if code != 0:
                            print(f"{rep},{query},{n},{len(w['data'])},{run + 1},,,{rss},error",
                                  flush=True)
                            print(out, file=sys.stderr)
                            break
                        build, elapsed, got = out.strip().split(",", 2)
                        ok = "ok" if got == expect_text(query, w) else f"MISMATCH {got[:80]}"
                        print(f"{rep},{query},{n},{len(w['data'])},{run + 1},{build},{elapsed},"
                              f"{rss},{ok}", flush=True)


def expect_text(query, w):
    """The driver prints counts as `b/l/w` and a line as its byte length and byte sum."""
    def c(t):
        return f"{t[0]}/{t[1]}/{t[2]}"

    def l(bs):
        return f"{len(bs)}:{sum(bs)}"
    e = w["expect"].get(query)
    return {"counts": lambda: c(e), "line": lambda: l(e),
            "edit": lambda: f"{c(e[0])} {l(e[1])}", "join": lambda: f"{c(e[0])} {l(e[1])}",
            "joinCounts": lambda: c(w["expect"]["counts"])}[query]()


def summarize(options):
    """Markdown tables of a kernel CSV on stdin: median first-check kernel ms per case.

    One table per mode; a cell lists the sizes in increasing order, separated by `/`. A value
    is the median over the `ok` runs, or the failure status. The CSV keeps every run and the
    second checks."""
    rows = [l.strip().split(",") for l in sys.stdin if l.strip() and not l.startswith("mode,")]
    cell = {}
    for r in rows:
        cell.setdefault(tuple(r[:4]), []).append(r)
    sizes = sorted({int(k[3]) for k in cell})

    def show(mode, rep, query):
        out = []
        for n in sizes:
            rs = cell.get((mode, rep, query, str(n)))
            ok = [float(r[8]) for r in rs or [] if r[6] == "ok"]
            out.append(f"{statistics.median(ok):,.1f}" if ok else rs[0][6] if rs else "–")
        return " / ".join(out)
    queries = [q for q in QUERIES if any(k[2] == q for k in cell)]
    for mode in ("build", "prebuilt"):
        if not any(k[0] == mode for k in cell):
            continue
        print(f"\n{mode}, kernel ms at {' / '.join(map(str, sizes))} lines:\n")
        print("| representation | " + " | ".join(queries) + " |")
        print("|---" + "|---:" * len(queries) + "|")
        if mode == "build" and any(k[2] == "decode" for k in cell):
            print("| *decode only* | " + show("build", "flat", "decode") + " |" * len(queries))
        for rep in REPS:
            if any(k[:2] == (mode, rep) for k in cell):
                print(f"| `{rep}` | " + " | ".join(show(mode, rep, q) for q in queries) + " |")


def summarize_native(options):
    """Markdown tables of a native CSV on stdin: median build and query ms, and peak RSS."""
    rows = list(csv.DictReader(sys.stdin))
    cell = {}
    for r in rows:
        cell.setdefault((r["lines"], r["rep"], r["query"]), []).append(r)
    queries = [q for q in QUERIES if any(k[2] == q for k in cell)]

    def ms(value):
        return f"{value:,.3f}" if value < 10 else f"{value:,.1f}"
    for n in sorted({k[0] for k in cell}, key=int):
        some = next(v for k, v in cell.items() if k[0] == n)[0]
        print(f"\n{int(n):,} lines, {int(some['bytes']):,} bytes; compiled ms:\n")
        print("| representation | build | " + " | ".join(queries) + " | peak RSS (MiB) |")
        print("|---" + "|---:" * (len(queries) + 2) + "|")
        for rep in REPS:
            runs = [cell.get((n, rep, q), []) for q in queries]
            if not any(runs):
                continue
            good = [[r for r in rs if r["result"] == "ok"] for rs in runs]
            med = [ms(statistics.median(float(r["query_ns"]) for r in g) / 1e6) if g else
                   (rs[0]["result"] if rs else "–") for g, rs in zip(good, runs)]
            builds = [float(r["build_ns"]) for g in good[:1] for r in g]
            build = ms(statistics.median(builds) / 1e6) if builds else "–"
            rss = max(int(r["max_rss_kib"]) for rs in runs for r in rs) / 1024
            print(f"| `{rep}` | {build} | " + " | ".join(med) + f" | {rss:.0f} |")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=["kernel", "native", "corpus", "summarize", "summarize-native"])
    parser.add_argument("--lines", default=None)
    parser.add_argument("--runs", type=int, default=3)
    parser.add_argument("--seconds", type=int, default=120)
    parser.add_argument("--modes", default="build,prebuilt")
    parser.add_argument("--reps", default=",".join(REPS))
    parser.add_argument("--queries", default=",".join(QUERIES))
    parser.add_argument("--keep", help="also write each generated kernel case to this directory")
    options = parser.parse_args()
    if options.command == "kernel":
        options.lines = options.lines or "32,128,512"
        kernel(options)
    elif options.command == "native":
        options.lines = options.lines or "1000,10000,100000"
        native(options)
    elif options.command == "corpus":
        sys.stdout.buffer.write(corpus(int(options.lines or 32)))
    elif options.command == "summarize":
        summarize(options)
    else:
        summarize_native(options)


if __name__ == "__main__":
    main()
