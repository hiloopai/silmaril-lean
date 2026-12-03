#!/usr/bin/env python3
"""Benchmark kernel-checked HDD reads on tiny synthetic and SQLite files.

The benchmark deliberately keeps generated stores and Lean build products in a
scratch directory.  It measures imports, one fresh check, named reuse, and one
batch of newly checked facts in separate processes.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import zipfile


ROOT = Path(__file__).resolve().parents[3]
ARCHIVE_URL = "https://sqlite.org/2026/sqlite-src-3540100.zip"
ARCHIVE_SHA256 = "387e7f6cad4797b17848c07d453dc6606917bb356a6cfe5a3abafd38c240c71b"
SOURCE_ID = "555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76"
REAL_FILES = {
    "sqlite-502": ("sqlite-src-3540100/ext/jni/src/org/sqlite/jni/annotation/package-info.java", 502),
    "sqlite-4087": ("sqlite-src-3540100/ext/rtree/rtreeH.test", 4087),
}
PHYSICAL_PAGES = (512, 4096)
WIDTHS = (1, 8, 64, 512)
sys.set_int_max_str_digits(1_000_000)
LEAN_BASE_PATH = ""


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def synthetic(name: str, length: int) -> bytes:
    return bytes(((i * 73 + 19) ^ (i >> 3)) & 0xFF for i in range(length))


def ensure_archive(path: Path) -> None:
    if path.is_file() and digest(path) == ARCHIVE_SHA256:
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(["curl", "--fail", "--location", "--retry", "2", "--output", str(path), ARCHIVE_URL],
                   check=True)
    if digest(path) != ARCHIVE_SHA256:
        raise RuntimeError("SQLite source archive SHA-256 does not match the pinned 3.54.1 archive")


def extract_real(archive: Path, output: Path) -> dict[str, dict[str, object]]:
    result = {}
    with zipfile.ZipFile(archive) as source:
        uuid = source.read("sqlite-src-3540100/manifest.uuid").decode().strip()
        if uuid != SOURCE_ID:
            raise RuntimeError("SQLite archive manifest.uuid does not match the pinned source ID")
        fossil_hashes = {}
        for line in source.read("sqlite-src-3540100/manifest").decode().splitlines():
            fields = line.split()
            if len(fields) >= 3 and fields[0] == "F":
                fossil_hashes[fields[1]] = fields[2]
        for name, (member, expected_size) in REAL_FILES.items():
            data = source.read(member)
            if len(data) != expected_size:
                raise RuntimeError(f"{member} has length {len(data)}, expected {expected_size}")
            expected_hash = fossil_hashes.get(member.removeprefix("sqlite-src-3540100/"))
            if expected_hash is None:
                raise RuntimeError(f"{member} is not an F record in the pinned Fossil manifest")
            observed_hash = hashlib.sha3_256(data).hexdigest()
            if observed_hash != expected_hash:
                raise RuntimeError(f"{member} does not match its Fossil manifest hash")
            target = output / f"{name}.bin"
            target.write_bytes(data)
            result[name] = {"path": member, "bytes": len(data), "sha256": digest(target),
                            "fossil_hash": expected_hash, "fossil_hash_algorithm": "SHA3-256",
                            "source_id": SOURCE_ID, "archive_sha256": ARCHIVE_SHA256}
    return result


def write_synthetic(output: Path) -> dict[str, dict[str, object]]:
    result = {}
    for name, length in (("synthetic-512", 512), ("synthetic-4096", 4096)):
        target = output / f"{name}.bin"
        target.write_bytes(synthetic(name, length))
        result[name] = {"bytes": length, "sha256": digest(target), "kind": "deterministic synthetic"}
    return result


def generated_name(source_name: str, page: int) -> str:
    return "Tiny" + source_name.replace("-", "").title().replace("Sqlite", "Sqlite") + f"P{page}"


def run_timed(argv: list[str], cwd: Path, log: Path, timeout: int,
              extra_env: dict[str, str] | None = None) -> dict[str, object]:
    timing = log.with_suffix(".time")
    log.parent.mkdir(parents=True, exist_ok=True)
    command = ["/usr/bin/time", "-f", "%e %U %S %M", "-o", str(timing), "--", *argv]
    started = time.perf_counter()
    with log.open("wb") as stream:
        process = subprocess.Popen(command, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT,
                                   env=dict(os.environ, LC_ALL="C", **(extra_env or {})))
        try:
            code = process.wait(timeout=timeout)
            status = "ok" if code == 0 else "error"
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait()
            code = -9
            status = "timeout"
    lines = timing.read_text().splitlines()
    fields = lines[-1].split()
    return {"status": status, "exit_code": code, "wall_seconds": float(fields[0]),
            "user_seconds": float(fields[1]), "sys_seconds": float(fields[2]),
            "peak_rss_kib": int(fields[3]), "elapsed_seconds": time.perf_counter() - started,
            "log": str(log)}


def expected_facts(data: bytes, page: int) -> list[dict[str, object]]:
    size = len(data)

    def value(off: int, count: int, padded: bool = False) -> tuple[int, int]:
        selected = data[off:off + count]
        if padded:
            selected += bytes(max(0, count - len(selected)))
            return int.from_bytes(selected, "little"), count
        return int.from_bytes(selected, "little"), len(selected)

    facts: list[dict[str, object]] = []
    byte_offsets = tuple(dict.fromkeys((0, 1, 7, page - 1, size - 1, size, size + 7)))
    for off in byte_offsets:
        facts.append({"op": "byte", "offset": off, "count": 1, "expected": value(off, 1)[0]})
    range_offsets = tuple(dict.fromkeys((0, 1, 7, page - 1, size - 1, size)))
    for width in WIDTHS:
        for off in range_offsets:
            if off + width <= size or off in (size - 1, size):
                expected, clipped = value(off, width)
                sliced, _ = value(off, width, padded=True)
                facts.append({"op": "slice", "offset": off, "count": width,
                              "expected": sliced, "length": width, "width": width})
                facts.append({"op": "range", "offset": off, "count": width,
                              "expected": expected, "length": clipped, "width": width})
                padded, _ = value(off, width, padded=True)
                facts.append({"op": "padded", "offset": off, "count": width,
                              "expected": padded, "length": width, "width": width})
    for off, count in ((0, 0), (size, 0), (size - 1, 8), (page - 1, 8)):
        if off >= 0:
            expected, clipped = value(off, count)
            facts.append({"op": "range", "offset": off, "count": count,
                          "expected": expected, "length": clipped, "width": count})
    for index in tuple(dict.fromkeys((0, (size - 1) // page))):
        selected = data[index * page:(index + 1) * page]
        selected += bytes(page - len(selected))
        facts.append({"op": "page", "offset": index * page, "count": page,
                      "expected": int.from_bytes(selected, "little"), "width": page,
                      "page_index": index})
    full, full_len = value(0, size)
    facts.append({"op": "range", "offset": 0, "count": size, "expected": full, "length": full_len,
                  "width": size, "label": "full-file-aligned"})
    if size > 1:
        shifted, shifted_len = value(1, size - 1)
        facts.append({"op": "range", "offset": 1, "count": size - 1, "expected": shifted,
                      "length": shifted_len, "width": size - 1, "label": "full-file-unaligned"})
    return facts


def representative_facts(facts: list[dict[str, object]]) -> list[dict[str, object]]:
    chosen = []
    wanted = (("byte", 0, 1), ("byte", None, 1), ("page", 0, None),
              ("range", 0, 1), ("range", None, 0), ("range", None, 8),
              ("range", None, 512), ("padded", None, 8), ("slice", 0, 8),
              ("range", 1, None))
    for op, offset, count in wanted:
        for fact in facts:
            if fact["op"] != op:
                continue
            if offset is not None and fact["offset"] != offset:
                continue
            if count is not None and fact["count"] != count:
                continue
            if fact not in chosen:
                chosen.append(fact)
                break
    return chosen


def lean_header(imports: list[str]) -> str:
    return "module\n" + "".join(f"public import {item}\n" for item in imports) + "\n"


def fact_term(namespace: str, fact: dict[str, object]) -> str:
    off, count, expected = fact["offset"], fact["count"], fact["expected"]
    expected = f"0x{expected:x}"
    if fact["op"] == "byte":
        return f"{namespace}.byte {off} = {expected}"
    if fact["op"] == "page":
        return f"{namespace}.page {fact['page_index']} = {expected}"
    if fact["op"] == "slice":
        return f"{namespace}.sliceLen {off} {count} = {fact['length']} ∧ {namespace}.slice {off} {count} = {expected}"
    if fact["op"] == "padded":
        return f"{namespace}.paddedLen {off} {count} = {fact['length']} ∧ {namespace}.padded {off} {count} = {expected}"
    return f"{namespace}.rangeLen {off} {count} = {fact['length']} ∧ {namespace}.range {off} {count} = {expected}"


def make_adapter(directory: Path, name: str, module: str) -> Path:
    source = directory / f"{name}.lean"
    source.write_text(lean_header([module, "Silmaril.Machine.HDD.Thms"]) + f"""\n@[expose] public section
namespace {name}
open Silmaril Silmaril.Machine.HDD {module}

def range (off count : Nat) : Nat :=
  let bytes := file.readRange off count
  bytes.read 0 bytes.len

def rangeLen (off count : Nat) : Nat := (file.readRange off count).len
def padded (off count : Nat) : Nat :=
  let bytes := file.readPadded off count
  bytes.read 0 bytes.len
def paddedLen (off count : Nat) : Nat := (file.readPadded off count).len
def slice (off count : Nat) : Nat :=
  let bytes := KBytes.slice (file.readRange 0 file.byteLength) off count
  bytes.read 0 bytes.len
def sliceLen (off count : Nat) : Nat :=
  (KBytes.slice (file.readRange 0 file.byteLength) off count).len
def byte (off : Nat) : Nat := (file.readByte off).toNat
def page (index : Nat) : Nat := (file.readPage index).val
end {name}
""")
    return source


def build_store(store: Path, timeout: int) -> list[dict[str, object]]:
    rows = []
    env = {"LEAN_PATH": os.pathsep.join((str(store), LEAN_BASE_PATH, os.environ.get("LEAN_PATH", "")))}
    for line in (store / "Registry.jsonl").read_text().splitlines():
        entry = json.loads(line)
        source = store / entry["source_path"]
        target = source.with_suffix(".olean")
        result = run_timed(["lean", "-j1", f"--root={store}", "-DwarningAsError=true",
                            "-o", str(target), str(source)], ROOT,
                           store / (source.stem + ".build.log"), timeout, env)
        rows.append({"module": entry["module"], "phase": "store-build", **result})
        if result["status"] != "ok":
            raise RuntimeError(f"failed to build generated store module {entry['module']}")
    return rows


def check_module(directory: Path, module: str, imports: list[str], body: str, out_name: str,
                 timeout: int, rows: list[dict[str, object]], tag: dict[str, object],
                 env: dict[str, str]) -> None:
    source = directory / f"{out_name}.lean"
    source.write_text(lean_header(imports) + body)
    result = run_timed(["lean", "-j1", f"--root={directory}",
                        "-DwarningAsError=true", "-o",
                        str(source.with_suffix(".olean")), str(source)], ROOT,
                       directory / f"{out_name}.log", timeout, env)
    rows.append({**tag, **result, "module": module, "source": str(source)})


def benchmark_source(source: Path, source_name: str, store: Path, page: int, adapters: Path,
                     results: list[dict[str, object]], timeout: int, samples: int,
                     full_matrix: bool) -> None:
    data = source.read_bytes()
    facts = expected_facts(data, page)
    measured_facts = facts if full_matrix else representative_facts(facts)
    name = generated_name(source_name, page)
    module = f"Generated.LeanHdd.{name}"
    adapter = make_adapter(adapters, name, module)
    adapter_mod = name
    lean_path = os.pathsep.join((str(store), str(adapters), LEAN_BASE_PATH,
                                 os.environ.get("LEAN_PATH", "")))
    env = {"LEAN_PATH": lean_path}
    results.extend({"source": source_name, "page_bytes": page, **row} for row in build_store(store, timeout))
    ingest = run_timed(["lean", "-j1", f"--root={adapters}",
                        "-DwarningAsError=true", "-o",
                        str(adapter.with_suffix(".olean")), str(adapter)], ROOT,
                       adapters / f"{name}.ingest.log", timeout, env)
    results.append({"source": source_name, "page_bytes": page, "phase": "ingest", **ingest})
    imports = [adapter_mod]
    namespace = adapter_mod
    for sample in range(1, samples + 1):
        for index, fact in enumerate(measured_facts):
            term = fact_term(namespace, fact)
            body = f"public theorem checked : {term} := by decide +kernel\n"
            out_name = f"{name}_First_{sample}_{index}"
            check_module(adapters, out_name, imports, body, out_name, timeout, results,
                         {"source": source_name, "page_bytes": page, "phase": "first",
                          "sample": sample, "operation": fact["op"], "offset": fact["offset"],
                          "count": fact["count"], "width": fact.get("width")}, env)
        chosen = (facts if full_matrix else measured_facts)[: min(64, len(facts))]
        batch_name = f"{name}_Batch_{sample}"
        declarations = "\n".join(f"public theorem {batch_name}.checked_{i} : {fact_term(namespace, fact)} := by decide +kernel"
                                  for i, fact in enumerate(chosen))
        check_module(adapters, batch_name, imports, declarations, batch_name, timeout, results,
                     {"source": source_name, "page_bytes": page, "phase": "batch-new",
                      "count": len(chosen)}, env)
        calls = "\n".join(f"public theorem reused_{i} : {fact_term(namespace, fact)} := {batch_name}.checked_{i}"
                           for i, fact in enumerate(chosen))
        reuse_name = f"{name}_Reuse_{sample}"
        check_module(adapters, reuse_name, [batch_name], calls + "\n",
                     reuse_name, timeout, results,
                     {"source": source_name, "page_bytes": page, "phase": "named-reuse",
                      "count": len(chosen)}, env)
    import_name = f"{name}_Import"
    check_module(adapters, import_name, imports, "public theorem imported : True := by trivial\n",
                 import_name, timeout, results,
                 {"source": source_name, "page_bytes": page, "phase": "import"}, env)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--samples", type=int, default=1)
    parser.add_argument("--timeout", type=int, default=120)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--synthetic-only", action="store_true")
    parser.add_argument("--full-matrix", action="store_true")
    args = parser.parse_args()
    global LEAN_BASE_PATH
    LEAN_BASE_PATH = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                             cwd=ROOT, text=True).strip()
    if args.samples < 1:
        parser.error("--samples must be positive")
    output = args.output.resolve()
    if output.exists():
        raise SystemExit(f"output already exists: {output}")
    (output / "inputs").mkdir(parents=True)
    generated, adapters = output / "generated", output / "adapters"
    generated.mkdir()
    adapters.mkdir()
    sources = write_synthetic(output / "inputs")
    archive = args.archive or output / "sqlite-src-3540100.zip"
    if not args.synthetic_only:
        ensure_archive(archive)
        sources.update(extract_real(archive, output / "inputs"))
    inventory = {name: {**meta, "path": str(output / "inputs" / f"{name}.bin")}
                 for name, meta in sources.items()}
    commands = []
    results: list[dict[str, object]] = []
    for source_name in sources:
        source = output / "inputs" / f"{source_name}.bin"
        for page in PHYSICAL_PAGES:
            name = generated_name(source_name, page)
            store = generated / name
            command = ["python3", "tools/lean-hdd/lean_hdd.py", "generate", str(source), str(store),
                       "--name", name, "--page-size", str(page), "--leaf-bytes", "4096", "--fanout", "4",
                       "--source-id", f"tiny-files/{source_name}/{page}"]
            started = time.perf_counter()
            subprocess.run(command, cwd=ROOT, check=True)
            commands.append({"argv": command, "seconds": time.perf_counter() - started,
                             "source": source_name, "page_bytes": page})
            benchmark_source(source, source_name, store, page, adapters, results, args.timeout, args.samples,
                             args.full_matrix)
    manifest = {"schema": 1, "source_id": SOURCE_ID, "archive_sha256": ARCHIVE_SHA256,
                "sources": inventory, "physical_pages": PHYSICAL_PAGES, "widths": WIDTHS,
                "samples": args.samples, "concurrency": 1, "commands": commands}
    (output / "run.json").write_text(json.dumps(manifest, indent=2) + "\n")
    with (output / "measurements.jsonl").open("w") as stream:
        for row in results:
            stream.write(json.dumps(row, sort_keys=True) + "\n")
    print(output / "run.json")
    return 0 if all(row["status"] == "ok" for row in results) else 1


if __name__ == "__main__":
    raise SystemExit(main())
