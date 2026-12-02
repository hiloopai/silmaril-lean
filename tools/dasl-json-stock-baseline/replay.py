#!/usr/bin/env python3
"""Replay the pinned stock JSON and JSONL entry points on Linux."""

import argparse
from contextlib import suppress
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import signal
import subprocess
import time

HEAD = "320420634470801a691a1a6ebd938e22324c15b3"
LEAN_COMMIT = "67dafde474fbaf278d6d7f822068549bf6e532fa"
FLAGS = ["-DautoImplicit=false", "-DwarningAsError=true"]
BUILD = ["lake", "build", "--wfail", "--no-cache"]
GIB = 1024**3
MIXED = b'"\xc3\xa9"\r\n-1.20\n{"k":[true,null,{"x":"\\uD800"}],"k":0}\nnull\n'
MODULE = "JsonlStock"
CGROUP_FILES = (
    "cpu.max", "cpuset.cpus.effective", "memory.max",
    "cpu/cpu.cfs_quota_us", "cpu/cpu.cfs_period_us",
    "cpuset/cpuset.cpus", "memory/memory.limit_in_bytes",
)
PATH_API = "Silmaril.Formats.JsonWire.Path.Defs"
PROFILE = "Silmaril.Formats.JsonPathProfile.Defs"
PARSE = """module

import Silmaril.Formats.Json.Thms
meta import Silmaril.Formats.Json.Thms

open Silmaril.Formats

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected input path")
  let bytes ← IO.FS.readBinFile path
  let some root := Json.parse? ⟨bytes⟩ | throw (IO.userError "JSON parse failed")
  IO.println (Json.events root).length
"""
ARRAY_SIZES = (1024, 4096, 16384, 32768, 65536, 165670)
WIDE_ARRAYS = (16, 17, 18, 20, 24, 25, 26, 27, 28, 31, 32, 64, 128, 256, 1024)
WIDE_STRINGS = (64, 65, 66, 67, 68, 72, 76, 79, 80, 96, 112, 128, 256, 512, 1024)
CASES = (
    *(f"inline_array_{n}" for n in ARRAY_SIZES),
    "ndjson_mixed_5k", "ndjson_many", "ndjson_64kib", "ndjson_1024kib",
    *(f"ndjson_wide_array_{n}" for n in WIDE_ARRAYS),
    *(f"ndjson_wide_string_{n}" for n in WIDE_STRINGS),
    "clang_small", "clang_mib",
)


def dump(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def compact(value):
    return json.dumps(value, separators=(",", ":")).encode("utf-8")


def files(directory):
    for root, _, names in os.walk(directory):
        for name in names:
            path = Path(root) / name
            try:
                if not path.is_symlink():
                    yield path, path.stat().st_size
            except FileNotFoundError:
                pass


def signal_group(pid, sig):
    with suppress(ProcessLookupError):
        os.killpg(pid, sig)


def wait_guarded(proc, deadline, directory):
    """Return wait4 status and usage, with a bounded whole-process-group stop."""
    check_disk = 0
    stop = None
    while True:
        pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
        if pid:
            proc.returncode = os.waitstatus_to_exitcode(status)
            if stop:
                signal_group(proc.pid, signal.SIGKILL)
            return usage, stop
        now = time.monotonic()
        if stop:
            if now >= deadline:
                signal_group(proc.pid, signal.SIGKILL)
        else:
            if now >= deadline:
                stop = "wall"
            elif now >= check_disk:
                if shutil.disk_usage(directory).free < 16 * GIB:
                    stop = "free_disk"
                elif sum(size for _, size in files(directory)) > 12 * GIB:
                    stop = "case_disk"
                check_disk = now + 2
            if stop:
                signal_group(proc.pid, signal.SIGTERM)
                deadline = now + 5
        time.sleep(0.05)


class Replay:
    def __init__(self, stock, directory, threads, producer):
        self.stock = stock
        self.directory = directory
        self.env = dict(os.environ, LC_ALL="C.UTF-8", LEAN_NUM_THREADS=str(threads))
        for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
            self.env.pop(key, None)
        self.paths = self.capture(["lake", "env", "printenv", "LEAN_PATH"]).split(os.pathsep)
        self.phases = []
        cgroup = Path("/sys/fs/cgroup")
        dump(directory / "environment.json", {
            "stock": HEAD, "lean": self.capture(["lean", "--version"]),
            "lake": self.capture(["lake", "--version"]),
            "threads": threads, "cpu_affinity": sorted(os.sched_getaffinity(0)),
            "cgroup": {name: (cgroup / name).read_text().strip()
                       for name in CGROUP_FILES if (cgroup / name).is_file()},
            "disk_free_bytes": shutil.disk_usage(directory).free,
            "uname": tuple(os.uname()), "producer": producer,
        })

    def capture(self, argv):
        return subprocess.check_output(argv, cwd=self.stock, env=self.env, text=True).strip()

    def run(self, phase, argv, *, cwd=None, lean_path=None, seconds=180, expected=None):
        cwd = cwd or self.directory
        env = self.env if lean_path is None else dict(self.env, LEAN_PATH=lean_path)
        argv = ["prlimit", f"--fsize={2 * GIB}", "--", *map(str, argv)]
        log = self.directory / f"{phase}.log"
        start = time.monotonic()
        with log.open("wb") as stream:
            with subprocess.Popen(argv, cwd=cwd, env=env, stdout=stream,
                                  stderr=subprocess.STDOUT, start_new_session=True) as proc:
                try:
                    usage, stop = wait_guarded(proc, start + seconds, self.directory)
                finally:
                    if proc.returncode is None:
                        signal_group(proc.pid, signal.SIGKILL)
                        proc.wait()
        row = {
            "phase": phase, "cwd": str(cwd), "argv": argv, "command": shlex.join(argv),
            "lean_path": lean_path, "guard_seconds": seconds, "stop": stop,
            "wall_seconds": round(time.monotonic() - start, 4),
            "peak_rss_kib": usage.ru_maxrss, "process_exit": proc.returncode,
        }
        self.phases.append(row)
        dump(self.directory / "phases.json", self.phases)
        print(f"{self.directory.name} {phase} {row['wall_seconds']:.2f}s "
              f"{usage.ru_maxrss} KiB {stop or proc.returncode}", flush=True)
        if expected is not None and proc.returncode == 0 and log.read_text().splitlines() != expected:
            raise RuntimeError(f"{log}: expected {expected!r}")
        return row

    def consumer(self, phase, imports, body="", *, runtime=False, expected=None, lib=None):
        mode = "meta " if runtime else ""
        source = self.directory / ("".join(s.title() for s in phase.split("_")) + ".lean")
        source.write_text("module\n\n" + "".join(f"{mode}import {m}\n" for m in imports)
                          + "\n" + body, encoding="utf-8")
        path = os.pathsep.join([str(lib or self.directory), *self.paths])
        self.run(phase, ["lean", *FLAGS, source], lean_path=path, seconds=150, expected=expected)

    def input(self, name, data, **shape):
        path = self.directory / name
        path.write_bytes(data)
        dump(self.directory / "input.json",
             {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(), **shape})
        return path

    def artifacts(self):
        suffixes = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".lean", ".c")
        dump(self.directory / "artifacts.json",
             {str(path.relative_to(self.directory)): size
              for path, size in sorted(files(self.directory)) if path.name.endswith(suffixes)})

    def inline(self, data, selections, events):
        source = self.input("source.json", data, events=events,
                            paths=[steps for steps, _, _ in selections])
        text = data.decode("utf-8")
        delimiter = "#"
        while '"' + delimiter in text:
            delimiter += "#"
        (self.directory / "Parse.lean").write_text(PARSE, encoding="utf-8")
        paths = ", ".join(json.dumps(steps) for steps, _, _ in selections)
        (self.directory / "Inline.lean").write_text(
            "module\n\npublic import Silmaril.Formats.MultipartData.Json\n\n"
            f'json_data datum := r{delimiter}"{text}"{delimiter} exposing {paths}\n', encoding="utf-8")
        env_path = os.pathsep.join([str(self.directory), *self.paths])
        self.run("parse_and_scan", ["lean", *FLAGS, "--run", "Parse.lean", source],
                 lean_path=env_path, expected=[str(events)])
        built = self.run("ingest_build", ["lean", *FLAGS, "-o", "Inline.olean",
                         "-i", "Inline.ilean", "-c", "Inline.c", "Inline.lean"], lean_path=env_path)
        if built["process_exit"] == 0:
            self.consumer("import_root", ["Inline"])
            facts = [f"example : datum_{name} = {value} := rfl\n"
                     f"example : datum.get? datum_{name}.path = some datum_{name} := datum_{name}.get?_path\n"
                     for _, name, value in selections]
            self.consumer("fact_one", ["Inline"], "open Silmaril.Formats\n\n" + facts[0])
            if len(facts) > 1:
                self.consumer("fact_few", ["Inline"], "open Silmaril.Formats\n\n" + "\n".join(facts))
            self.consumer("traverse", ["Inline"], "#eval (Silmaril.Formats.Json.events datum).length\n",
                          runtime=True, expected=[str(events)])

    def link_packages(self, generated):
        lib = generated / ".lake/build/lib/lean"
        lib.mkdir(parents=True)
        stock_lib = self.stock / ".lake/build/lib/lean"
        for entry in map(Path, self.paths):
            if entry == stock_lib:
                (lib / "Silmaril").symlink_to(entry / "Silmaril", target_is_directory=True)
            elif entry.is_dir():
                for module in entry.iterdir():
                    link = lib / module.name
                    if not link.is_symlink():
                        link.symlink_to(module)
        shutil.copyfile(self.stock / "lean-toolchain", generated / "lean-toolchain")
        return lib

    def ndjson(self, data, caps, pages, events=None, query=None, seconds=180, resume=False):
        rows = data.count(b"\n")
        source = self.input("source.ndjson", data, records=rows, caps=caps, pages=pages, events=events)
        generated = self.directory / "generated"
        emitted = self.run("emit", ["lake", "env", "lean", *FLAGS, "--run",
                           "tools/multipart-jsonl/MultipartJsonlEmit.lean",
                           source, generated, "Stock", *caps], cwd=self.stock, seconds=seconds)
        if emitted["process_exit"] != 0:
            return
        if len(list((generated / MODULE).glob("Page*.lean"))) != pages:
            raise RuntimeError("unexpected page count")
        lib = self.link_packages(generated)
        page = MODULE + ".Page0"
        first = self.run("page0_build", [*BUILD, "+" + page], cwd=generated, seconds=seconds)
        if events is None:
            return
        index = self.run("index_build", [*BUILD, f"+{MODULE}.Index"], cwd=generated, seconds=seconds)
        if index["process_exit"] == 0:
            self.consumer("import_index", [MODULE + ".Index"], lib=lib)
        if first["process_exit"] == 0:
            self.consumer("import_page", [page], lib=lib)
            self.consumer("fact_decode", [page], f"""open Silmaril.Formats.Multipart
example : Jsonl.parse {page}.page.group.firstItem {page}.page.group.wire.start
    {page}.page.wire = .ok {page}.page.records := {page}.page.decoded
""", lib=lib)
            if query:
                self.page_queries(page, lib, query, resume)
        if first["process_exit"] != 0 or index["process_exit"] != 0:
            return
        remaining = self.run("pages_remaining", [*BUILD, "Pages"], cwd=generated, seconds=seconds)
        if resume and remaining["stop"] == "wall":
            remaining = self.run("pages_resume", [*BUILD, "Pages"], cwd=generated, seconds=seconds)
        if remaining["process_exit"] != 0:
            return
        concordance = self.run("concordance", [*BUILD, "Concordance"], cwd=generated, seconds=seconds)
        if concordance["process_exit"] == 0:
            self.concordance_checks(lib, data, rows, pages, events)

    def page_queries(self, page, lib, query, many):
        row, path, value = query
        imports = [page, PATH_API]
        opens = "open Silmaril.Formats\nopen scoped Silmaril.Formats.JsonWire.Path\n\n"
        body = f"""meta def chosen : Option (Bool × Nat × Int) := do
  let record ← {page}.page.tokens.get? {row}
  match JsonWire.Path.get? record.value {path} with
  | some (.scalar (some (.number d))) => some (d.negative, d.coefficient, d.exponent)
  | _ => none

#eval chosen
"""
        self.consumer("import_path", imports, lib=lib)
        self.consumer("import_path_runtime", imports, runtime=True, lib=lib)
        self.consumer("fact_path", imports, opens + body, runtime=True, expected=[value], lib=lib)
        if many:
            extra = f"""#eval do
  let record ← {page}.page.tokens.get? 1
  let .scalar (some (.string units)) ← JsonWire.Path.get? record.value [1] | none
  some (units.map UInt16.toNat)
#eval do
  let record ← {page}.page.tokens.get? 2
  let .scalar (some (.number d)) ← JsonWire.Path.get? record.value [0] | none
  some (record.text.start.value, d.coefficient)
"""
            self.consumer("fact_few", imports, opens + body + extra, runtime=True,
                          expected=[value, "some [120]", "some (16, 1)"], lib=lib)
            profile = f"""meta def chosen : Option (Bool × Nat × Int) := do
  let record ← {page}.page.tokens.get? 0
  match JsonPathProfile.resolve record.value [.fromEnd ⟨2, by decide⟩] with
  | .ok (some (.scalar (some (.number d)))) => some (d.negative, d.coefficient, d.exponent)
  | _ => none

#eval chosen
"""
            self.consumer("fact_profile", [page, PROFILE], "open Silmaril.Formats\n\n" + profile,
                          runtime=True, expected=[value], lib=lib)

    def concordance_checks(self, lib, data, rows, pages, events):
        imports = [MODULE + ".Concordance"]
        opens = "open Silmaril.Formats Silmaril.Formats.Multipart\n\n"
        self.consumer("import_all", imports, lib=lib)
        self.consumer("fact_global", imports, opens + f"""example : {MODULE}.sourceBytes = {MODULE}.pageBytes := {MODULE}.sourceBytes_eq
example : {MODULE}.sourceBytes.length = {len(data)} := {MODULE}.sourceLength_eq
example : {MODULE}.manifest.groups = {MODULE}.checkedGroups := {MODULE}.manifestGroups_eq
example : Jsonl.GroupSequence 0 {pages} 0 {rows} {MODULE}.manifest.groups :=
  {MODULE}.manifestGroups_contiguous
""", lib=lib)
        self.consumer("traverse_bytes", imports,
                      f"#eval ({MODULE}.pageBytes.length, {MODULE}.pageBytes.foldl (fun n b => n + b.toNat) 0)\n",
                      runtime=True, expected=[f"({len(data)}, {sum(data)})"], lib=lib)
        definitions = "\n".join(f"private meta def p{i} : List Jsonl.Record := {MODULE}.Page{i}.page.records"
                                for i in range(pages))
        page_list = ", ".join(f"p{i}" for i in range(pages))
        self.consumer("traverse_ast", imports, opens + definitions + f"""
#eval ([{page_list}] : List (List Jsonl.Record)).foldl
  (fun acc page => page.foldl (fun n row => n + (JsonWire.events row.value).length) acc) 0
""", runtime=True, expected=[str(events)], lib=lib)


def event_count(value):
    if isinstance(value, dict):
        return 2 + sum(1 + event_count(child) for child in value.values())
    if isinstance(value, list):
        return 2 + sum(map(event_count, value))
    return 1


def run_case(replay, case, ast_path):
    if case.startswith("inline_array_"):
        size = int(case.rsplit("_", 1)[1])
        indices = (0, 16, size - 1) if size <= 4096 else (0,)
        selections = [([i], str(i), f".scalar (some (.number ⟨false, {i}, 0⟩))") for i in indices]
        replay.inline(compact(list(range(size))), selections, size + 2)
    elif case.startswith("clang_"):
        size = ast_path.stat().st_size
        bounds = (1, 1024**2) if case == "clang_small" else (1024**2, 2 * 1024**2)
        if not bounds[0] <= size < bounds[1]:
            raise ValueError(f"{ast_path}: expected {bounds[0]} to {bounds[1] - 1} bytes")
        wire = ast_path.read_bytes()
        value = json.loads(wire)
        selections = []
        for path, expected in [
            (["kind"], "TranslationUnitDecl"),
            (["inner", 10, "inner", 2, "inner", 3, "kind"], "ReturnStmt"),
        ]:
            selected = value
            for step in path:
                selected = selected[step]
            if selected != expected:
                raise ValueError(f"{ast_path}: unexpected value at {path}: {selected!r}")
            selections.append((path, "_".join(map(str, path)),
                               f".scalar (some (.string {list(map(ord, expected))}))"))
        replay.inline(wire, selections, event_count(value))
    elif case == "ndjson_mixed_5k":
        replay.ndjson(MIXED * 93, (16, 256), 24, 1488, (1, "[]", "some (true, 120, -2)"))
    elif case == "ndjson_many":
        replay.ndjson(b'[1,"x"]\n' * 1024, (8, 64), 128, 4096,
                      (0, "[0]", "some (false, 1, 0)"), resume=True)
    elif case in ("ndjson_64kib", "ndjson_1024kib"):
        pages = 16 if case == "ndjson_64kib" else 256
        row = b'"abcdefghijklmnopqrstuvwxyz0123456789' + b"x" * 25 + b'"\n'
        replay.ndjson(row * (pages * 64), (64, 4096), pages, pages * 64, seconds=420)
    else:
        size = int(case.rsplit("_", 1)[1])
        value = list(range(size)) if "_array_" in case else "x" * size
        wire = compact(value) + b"\n"
        replay.ndjson(wire, (1, len(wire)), 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True, help="prepared pinned checkout")
    parser.add_argument("--out", type=Path, required=True, help="parent of fresh per-case directories")
    parser.add_argument("--ast", type=Path, help="verbatim clang-ast.json for a single Clang case")
    parser.add_argument("--producer-head", help="Git commit of the producer recipe and fixture")
    parser.add_argument("cases", nargs="+", choices=CASES)
    args = parser.parse_args()
    clang = any(case.startswith("clang_") for case in args.cases)
    if clang and (len(args.cases) != 1 or args.ast is None or not args.producer_head):
        parser.error("a Clang case requires a single case, --ast and --producer-head")
    stock = args.stock.resolve()
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=stock, text=True).strip() != HEAD:
        parser.error(f"stock must be checked out at {HEAD}")
    if subprocess.check_output(["lean", "--githash"], cwd=stock, text=True).strip() != LEAN_COMMIT:
        parser.error(f"expected Lean commit {LEAN_COMMIT}")
    out = args.out.resolve()
    for case in args.cases:
        directory = out / case
        directory.mkdir(parents=True)
        threads = {"ndjson_64kib": 8, "ndjson_1024kib": 5}.get(case, 1)
        replay = Replay(stock, directory, threads, args.producer_head)
        try:
            run_case(replay, case, args.ast)
        finally:
            replay.artifacts()


if __name__ == "__main__":
    main()
