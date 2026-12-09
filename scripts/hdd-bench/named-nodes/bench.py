#!/usr/bin/env python3
"""Generate and measure a bounded A/B named-node HDD experiment."""
from __future__ import annotations
import argparse, hashlib, json, os, re, resource, shutil, subprocess, sys, time
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
GEN = REPO / "tools/lean-hdd/lean_hdd.py"
VARIANT = Path(__file__).with_name("variant.py")
SHA256 = "1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660"
SAMPLES = [("tiny", 0, 1), ("near-sector", 4095, 1), ("cross-sector", 4093, 8),
           ("zero", 69, 1), ("leaf-cross", 32767, 1)]


def run(argv, cwd=REPO, env=None):
    started = time.perf_counter()
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    log = Path("/tmp") / f"named-nodes-{os.getpid()}-{time.time_ns()}.log"
    with log.open("w+") as stream:
        proc = subprocess.Popen(argv, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT, text=True)
        peak_rss = 0
        while proc.poll() is None:
            try:
                status = Path(f"/proc/{proc.pid}/status").read_text()
                match = re.search(r"^VmRSS:\s+(\d+) kB$", status, re.MULTILINE)
                if match:
                    peak_rss = max(peak_rss, int(match.group(1)))
            except FileNotFoundError:
                pass
            time.sleep(0.005)
        result = proc.returncode
        stream.flush()
        stream.seek(0)
        output = stream.read()
    after = resource.getrusage(resource.RUSAGE_CHILDREN)
    try:
        log.unlink()
    except FileNotFoundError:
        pass
    return {"status": "ok" if result == 0 else "error", "exit": result,
            "elapsed_s": time.perf_counter() - started,
            "cpu_user_s": after.ru_utime - before.ru_utime,
            "cpu_sys_s": after.ru_stime - before.ru_stime,
            "peak_rss_kib": peak_rss, "output": output[-4000:]}


def files(root, suffix):
    return sorted(root.rglob(f"*{suffix}"))


def inventory(root):
    generated = root / "Generated"
    sources = files(generated, ".lean")
    oleans = files(generated, ".olean")
    declarations = 0
    for source in sources:
        declarations += len(re.findall(r"^(?:def|theorem|abbrev|structure|inductive|class|instance)\b", source.read_text(), re.MULTILINE))
    return {"source_bytes": sum(p.stat().st_size for p in sources),
            "olean_bytes": sum(p.stat().st_size for p in oleans),
            "source_files": len(sources), "olean_files": len(oleans),
            "declarations": declarations}


def lean_env(root):
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join((str(root), str(REPO / ".lake/build/lib/lean")))
    env["LC_ALL"] = "C"
    return env


def compile_variant(root, out):
    env = lean_env(root)
    rows = []
    leaves = sorted((root / "Generated/LeanHdd/NamedNodes").glob("Leaf_*.lean"))
    for source in leaves + [root / "Generated/LeanHdd/NamedNodes.lean"]:
        target = source.with_suffix(".olean")
        row = run(["lake", "env", "lean", "-j1", f"--root={root}",
                   "-DwarningAsError=true", "-DautoImplicit=false", "-DmaxHeartbeats=5000000",
                   "-o", str(target), str(source)], env=env)
        row["source"] = str(source.relative_to(root))
        rows.append(row)
        if row["status"] != "ok":
            raise RuntimeError(json.dumps(row))
    return rows


def write_checks(root, out, variant):
    module = "Generated.LeanHdd.NamedNodes"
    namespace = "Generated.LeanHdd.NamedNodes"
    imports = f"module\n\npublic import {module}\n\n"
    facts = []
    for name, offset, length in SAMPLES:
        expected = int.from_bytes((Path(out) / "sample.bin").read_bytes()[offset:offset + length], "little")
        facts.append((name, f"{namespace}.file.readByte {offset} = {expected}"))
    facts.append(("aligned-subtree", f"{namespace}.file.readRange 0 16384 = {namespace}.tree.readRange 0 16384"))
    imports_path = root / "BenchImport.lean"
    imports_path.write_text(imports)
    heavy_path = root / "BenchHeavy.lean"
    heavy_lines = [f"example : {fact} := by decide +kernel" for name, fact in facts[:-1]]
    heavy_lines.append(f"example : {facts[-1][1]} := Silmaril.Machine.HDD.File.readRange_eq_root {namespace}.file (by decide) (by decide)")
    heavy_path.write_text(imports + "\n".join(heavy_lines) + "\n")
    route = f"{namespace}.Leaf_00000000.source_00000000_00"
    route_type = (f"{namespace}.Leaf_00000000.tree.readRange (0 + 0) 8 = "
                  f"{namespace}.Leaf_00000000.sector_00000000.toBytes.readClipped 0 8")
    reuse_path = root / "BenchReuse.lean"
    reuse_path.write_text(imports + "\n".join(
        f"example : {route_type} := by exact {route} 0 8 (by decide) (by decide)" for _ in range(256)) + "\n")
    chunk_path = root / "BenchChunk.lean"
    chunk_path.write_text(imports + "\n".join(
        f"example : {route_type} := by exact {route} 0 8 (by decide) (by decide)" for _ in range(1024)) + "\n")
    return [imports_path, heavy_path, reuse_path, chunk_path], [name for name, _ in facts]


def measure_module(root, source, out, phase, variant):
    env = lean_env(root)
    target = source.with_suffix(".olean")
    row = run(["lake", "env", "lean", "-j1", f"--root={root}",
               "-DwarningAsError=true", "-DautoImplicit=false", "-DmaxHeartbeats=5000000",
               "-Dprofiler=true", "-Dprofiler.threshold=1000000000", "-o", str(target), str(source)], env=env)
    row.update(variant=variant, phase=phase, generated=inventory(root))
    return row


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    source = args.input.resolve()
    if hashlib.sha256(source.read_bytes()).hexdigest() != SHA256:
        raise SystemExit("input SHA-256 does not match the pinned SQLite ELF")
    output = args.output.resolve()
    if output.exists():
        raise SystemExit(f"output exists: {output}")
    output.mkdir(parents=True)
    sample = output / "sample.bin"
    sample.write_bytes(source.read_bytes()[:65536])
    metadata = {"input": str(source), "input_bytes": source.stat().st_size,
                "input_sha256": SHA256, "sample_bytes": sample.stat().st_size,
                "page_size": 4096, "leaf_bytes": 32768, "fanout": 2,
                "samples": [{"name": n, "offset": o, "length": l} for n, o, l in SAMPLES],
                "variants": {}}
    rows = []
    for label in ("A", "B"):
        root = output / label
        started = time.perf_counter()
        gen = run([sys.executable, str(GEN), "generate", str(sample), str(root),
                   "--name", "NamedNodes", "--page-size", "4096", "--leaf-bytes", "32768",
                   "--fanout", "2", "--layout", "hierarchical", "--source-id", "sqlite-elf-prefix-64k",
                   "--provenance", f"sha256={SHA256}"] , env=dict(os.environ, PYTHONPATH=str(GEN.parent)))
        if gen["status"] != "ok": raise SystemExit(json.dumps(gen))
        if label == "B":
            shutil.rmtree(root)
            root_a = output / "A"
            variant = run([sys.executable, str(VARIANT), str(root_a), str(root)])
            if variant["status"] != "ok": raise SystemExit(json.dumps(variant))
        build_rows = compile_variant(root, output)
        sources, fact_names = write_checks(root, output, label)
        phase_rows = [measure_module(root, sources[0], output, "import-only", label),
                      measure_module(root, sources[1], output, "fresh-heavy-batch", label),
                      measure_module(root, sources[2], output, "loaded-reuse", label),
                      measure_module(root, sources[3], output, "loaded-chunk-batch", label)]
        rows.extend({**row, "variant": label} for row in build_rows)
        rows.extend(phase_rows)
        metadata["variants"][label] = {"generation": gen, "clean_build_elapsed_s": time.perf_counter() - started,
                                        "inventory": inventory(root), "facts": fact_names}
    (output / "measurements.jsonl").write_text("\n".join(json.dumps(row, sort_keys=True) for row in rows) + "\n")
    (output / "run.json").write_text(json.dumps(metadata, indent=2) + "\n")
    print(output / "run.json")

if __name__ == "__main__":
    main()
