#!/usr/bin/env python3
"""Measure guarded DASL imports and the pinned stock Lean JSON control."""

import argparse
import hashlib
import json
import os
import platform
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
LAKE = os.environ.get("LAKE", "lake")
TARGETS = ["+Silmaril.Formats.Dasl.Json.Elab.Checks", "+Mathlib.Algebra.BigOperators.Group.Finset.Basic"]


def quote(text):
    return json.dumps(text, ensure_ascii=False)


def digest(path):
    with path.open("rb") as data:
        return hashlib.file_digest(data, "sha256").hexdigest()


def prepare(kind, count, out, env):
    if kind.startswith("clang-"):
        label = kind.removeprefix("clang-")
        if label == "small":
            native = ROOT / "tools/dasl-producers/fixtures/clang-ast.json"
            last = 10
        else:
            producer = ROOT / "tools/dasl-producers/produce.py"
            with (out / "producer.log").open("w") as log:
                subprocess.run(["/usr/bin/python3", producer, "ast", out / "native", "--copies", label],
                               env=env, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=120)
            native = out / "native/clang-ast.json"
            last = 4 + 6 * int(label)
        if label == "small":
            source = out / "input.json"
            shutil.copyfile(native, source)
        else:
            source = native
        return source, "json", [(["inner", last, "inner", 2, "inner", 3, "kind"], "ReturnStmt"),
                                (["inner", last, "kind"], "FunctionDecl")], ["inner", last + 1]

    payload = "abcdefghij" * 25
    if kind == "wide":
        value = {f"k{i:05}": f"{i:05}-" + payload for i in reversed(range(count))}
        value["late"] = [True, None, {"target": "checked"}]
        source = out / "input.json"
        source.write_bytes((json.dumps(value, separators=(",", ":")) + "\n").encode())
        return source, "json", [(["late", 2, "target"], "checked"), (["late", 1], None),
                                (["k00000"], "00000-" + payload)], ["k99999" if count <= 99999 else "missing"]
    if kind == "many":
        source = out / "input.jsonl"
        with source.open("wb") as stream:
            for i in range(count):
                row = [i, f"{i:05}-" + payload, {"target": None}]
                stream.write((json.dumps(row, separators=(",", ":")) + "\n").encode())
        return source, "ndjson", [([count - 1, 2, "target"], None), ([count // 2, 0], count // 2)], [count]
    source = out / "input.json"
    source.write_bytes('{"λ":[null,true,{"kind":"élan","number":1E+003}]}\n'.encode())
    return source, "json", [(["λ", 2, "kind"], "élan"), (["λ", 0], None), (["λ", 1], True)], ["λ", 3]


def term_path(path):
    return "[" + ", ".join(f".key {quote(step)}" if isinstance(step, str) else f".index {step}" for step in path) + "]"


def scalar(value, stock=False):
    if value is None:
        return ".null"
    if isinstance(value, bool):
        return ".bool true" if value else ".bool false"
    if isinstance(value, str):
        return f".{'str' if stock else 'string'} {quote(value)}"
    return f"toJson ({value} : Nat)" if stock else f".i64 {value}"


def path_examples(probes, absent=None):
    examples = [f"example : lookup Data {term_path(path)} = some ({scalar(value)}) :=\n"
                f"  dasl_path% Data {quote(path)}\n" for path, value in probes]
    if absent is not None:
        examples.append(f"example : lookup Data {term_path(absent)} = none := dasl_path% Data {quote(absent)}\n")
    return "\n".join(examples)


class Run:
    def __init__(self, args):
        self.out = args.output.resolve()
        self.out.mkdir(parents=True)
        self.env = os.environ.copy()
        self.env["LEAN_PATH"] = f"{self.out}{os.pathsep}" + self.lake_env(["printenv", "LEAN_PATH"])
        self.lean = self.lake_env(["sh", "-c", "command -v lean"])
        self.options = ["-j1", f"-M{args.memory_mib}", "-DautoImplicit=false", "-DwarningAsError=true"]
        self.memory = args.memory_mib
        self.report = {
            "commit": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
            "lean": self.lake_env(["lean", "--version"]),
            "toolchain": (ROOT / "lean-toolchain").read_text().strip(),
            "lock_sha256": digest(ROOT / "lake-manifest.json"),
            "platform": platform.platform(), "python": sys.version.split()[0],
            "case": args.case, "count": args.count, "phases": {},
        }

    def lake_env(self, args):
        return subprocess.check_output([LAKE, "env", *args], cwd=ROOT, text=True).strip()

    def write(self, name, text):
        path = self.out / name
        path.write_text(text, encoding="utf-8")
        return path

    def save(self):
        self.write("report.json", json.dumps(self.report, indent=2) + "\n")

    def measure(self, phase, seconds, args):
        cmd = [self.lean, *self.options, *map(str, args)]
        metrics = self.out / f"{phase}.time"
        log = self.out / f"{phase}.log"
        with log.open("w") as stream:
            result = subprocess.run(
                ["/usr/bin/time", "-f", "wall_seconds=%e\npeak_rss_kib=%M", "-o", metrics,
                 "timeout", "--kill-after=5", str(seconds), *cmd],
                cwd=ROOT, env=self.env, stdout=stream, stderr=subprocess.STDOUT,
            )
        raw_times = dict(line.split("=", 1) for line in metrics.read_text().splitlines() if "=" in line)
        times = {"wall_seconds": float(raw_times["wall_seconds"]), "peak_rss_kib": int(raw_times["peak_rss_kib"])}
        self.report["phases"][phase] = dict(times, exit=result.returncode, command=cmd,
                                              timeout_seconds=seconds, memory_mib=self.memory)
        self.save()
        print(phase, result.returncode, times, flush=True)
        return result.returncode == 0


def replay(args):
    subprocess.run([LAKE, "build", "--wfail", *TARGETS], cwd=ROOT, check=True)
    run = Run(args)
    source, mode, probes, absent = prepare(args.case, args.count, run.out, run.env)
    run.report["source"] = {"bytes": source.stat().st_size, "sha256": digest(source), "mode": mode}
    run.save()
    needle = [{"path": path, "value": value} for path, value in probes]
    runtime_ok = run.measure("stock-runtime", 60, ["--run", HERE / "Stock.lean", source, mode, quote(needle)])
    root_flag = f"--root={run.out}"
    stock = run.out / "Stock.olean"
    if source.stat().st_size > 2**21:
        run.report["stock_kernel_path_skip"] = "source literal exceeds 2 MiB"
        run.save()
    elif run.measure(
        "stock-driver", 60, [f"--root={HERE}", "-o", stock, HERE / "Stock.lean"]
    ):
        path, value = probes[0]
        stock_kernel = run.write("StockKernel.lean", f'''module
import Stock
open Lean DaslReplay.Stock
private def input := {quote(source.read_bytes().decode())}
private def steps : Array Json := #[{", ".join(f".str {quote(x)}" if isinstance(x,str) else f"toJson ({x} : Nat)" for x in path)}]
example : (decode {str(mode == "ndjson").lower()} input).bind (select · steps) = .ok ({scalar(value, stock=True)}) := rfl
''')
        run.measure("stock-kernel-path", args.traversal_seconds, [root_flag, stock_kernel])

    scanner = run.write("Scan.lean", f'''module
meta import Lean.Elab.Command
meta import Silmaril.Formats.Dasl.Json.Elab.Scan
open Lean
run_cmd do
  let input ← IO.FS.readBinFile {quote(str(source))}
  match Silmaril.Formats.Dasl.Json.Elab.scan input .{mode} with
  | .ok _ => logInfo m!"scanner accepted {{input.size}} bytes"
  | .error why => throwError "{{why}}"
''')
    run.measure("scan-control", 60, [root_flag, scanner])

    phase = run.write("build.phase", "before-import")
    request = [f"path{i} = {quote(path)}" for i, (path, _) in enumerate(probes)]
    request.append(f"missing = {quote(absent)}")
    ndjson = " as_ndjson" if mode == "ndjson" else ""
    dataset = run.write("Dataset.lean", f'''module
public import Silmaril.Formats.Dasl.Json.Source.Thms
public import Silmaril.Formats.Dasl.Json.Certificate.Thms
meta import Silmaril.Formats.Dasl.Json.Elab
run_cmd IO.FS.writeFile {quote(str(phase))} "import-command"
dasl_json Data from_file {quote(source.relative_to(run.out).as_posix())}{ndjson} paths [{", ".join(request)}]
run_cmd IO.FS.writeFile {quote(str(phase))} "import-command-complete"
''')
    public = run.out / "Dataset.olean"
    profile = ["-Dprofiler=true", "-Dprofiler.threshold=1000000"] if args.profile else []
    built = run.measure("ingest-kernel-build", args.seconds, [root_flag, *profile, "-o", public, dataset])
    run.report["last_build_stage"] = phase.read_text()
    artifact_paths = [public, public.with_suffix(".olean.private"), public.with_suffix(".olean.server")]
    run.report["artifacts"] = {p.name: {"bytes": p.stat().st_size, "sha256": digest(p)}
                               for p in artifact_paths if p.is_file()}
    run.save()
    if not built:
        return False

    public_setup = run.write("public.json", json.dumps({"name": "Consumer", "isModule": True, "plugins": [], "dynlibs": [],
                            "options": {},
                            "importArts": {"Dataset": [[str(public)], []]}}))
    imports = "module\nimport Dataset\nimport Silmaril.Formats.Dasl.Json.Certificate.Elab\nopen Silmaril.Formats.Dasl.Json\n"
    consumers_ok = True
    for phase_name, checks in [("import-only", ""), ("one-path", path_examples(probes[:1])),
                               ("few-paths", path_examples(probes, absent))]:
        consumer = run.write("Consumer.lean", imports + checks)
        consumers_ok = run.measure(phase_name, 60, [f"--setup={public_setup}", consumer]) and consumers_ok

    traversal = run.out / "Traversal.olean"
    if runtime_ok and run.measure("traversal-driver", 60, [f"--root={HERE}", "-o", traversal, HERE / "Traversal.lean"]):
        nodes = re.search(r"nodes=(\d+)", (run.out / "stock-runtime.log").read_text()).group(1)
        imports = "module\nimport all Dataset\nimport Traversal\n"
        kernel = run.write("Kernel.lean", imports + f"example : DaslReplay.nodeCount Data = {nodes} := rfl\n")
        run.measure("kernel-full-traversal", args.traversal_seconds, [root_flag, kernel])
        native = run.write("Runtime.lean", imports + "#eval DaslReplay.nodeCount Data\n")
        run.measure("runtime-full-traversal", args.traversal_seconds, [root_flag, native])
    return runtime_ok and consumers_ok


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new output directory outside the checkout")
    parser.add_argument("--case", choices=["mixed", "wide", "many", "clang-small", "clang-12", "clang-64", "clang-512"], default="mixed")
    parser.add_argument("--count", type=int, default=24, help="width or row count for synthetic cases")
    parser.add_argument("--seconds", type=int, default=120, help="wall guard for ingest and kernel build")
    parser.add_argument("--traversal-seconds", type=int, default=60)
    parser.add_argument("--memory-mib", type=int, default=8192)
    parser.add_argument("--profile", action="store_true", help="record Lean's cumulative ingest stage timings")
    args = parser.parse_args()
    if min(args.count, args.seconds, args.traversal_seconds, args.memory_mib) <= 0:
        parser.error("counts and guards must be positive")
    if not replay(args):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
