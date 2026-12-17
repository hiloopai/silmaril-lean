#!/usr/bin/env python3
"""Run definitional-equality probes with fixed Lean resource limits.

Failures are measurements, not successful proofs. The committed ConversionChecks
module supplies the pass/fail regression root; this script records the envelope.
Requires Python 3, the pinned Lake/Lean toolchain, and GNU time.
"""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import time

ROOT = Path(__file__).resolve().parents[2]


def source(route, size, budget):
    data = bytes((i * 73 + 19) % 256 for i in range(size))
    value = hex(int.from_bytes(data, "little"))
    prefix = f"""module
import Silmaril.Prelude.Bits.Checked.Thms
open Silmaril Silmaril.KBits
set_option exponentiation.threshold 1000000
set_option maxRecDepth 100000
set_option maxHeartbeats {budget}
private def v : Nat := {value}
private def bytes : KBytes := .leaf {size} v
private def bits : KBits := ofKBytes bytes
"""
    terms = {
        "import-packed": f"bits = leaf (8 * {size}) v",
        "import-list": f"ofList (bytes.toList.flatMap Packed.octetBits) = leaf (8 * {size}) v",
        "export-packed": "bits.toKBytes? = some bytes",
        "export-list": "(ofList bits.toList).toKBytes? = some bytes",
    }
    return prefix + "example : " + terms[route] + " := rfl\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--sizes", type=int, nargs="+", default=[64, 256, 1024])
    parser.add_argument("--budgets", type=int, nargs="+", default=[2000, 20000, 200000])
    parser.add_argument("--timeout", type=float, default=20)
    args = parser.parse_args()
    if any(n <= 0 for n in args.sizes) or any(n <= 0 for n in args.budgets) or args.timeout <= 0:
        parser.error("sizes, budgets, and timeout must be positive")
    if shutil.which("time") is None or not Path("/usr/bin/time").is_file():
        parser.error("GNU time is required at /usr/bin/time")
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    lake = shutil.which("lake")
    if lake is None:
        raise SystemExit("lake must be on PATH (use the repository's pinned toolchain)")
    subprocess.run([lake, "build", "--wfail", "+Silmaril.Prelude.Bits.ConversionChecks"], cwd=ROOT, check=True)
    version = subprocess.check_output([lake, "env", "lean", "--version"], cwd=ROOT, text=True).strip()
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    sources = sorted((ROOT / "Silmaril/Prelude/Bits").rglob("*.lean"))
    sources += sorted((ROOT / "Silmaril/Proofs/Prelude/Bits").rglob("*.lean"))
    sources.append(Path(__file__).resolve())
    metadata = dict(toolchain=version, revision=revision,
                    source_sha256={str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
                                   for p in sources},
                    memory_mb=1024, stack_kb=16384,
                    maxRecDepth=100000, exponentiation_threshold=1000000, timeout_seconds=args.timeout,
                    fixture="octet i = (73*i + 19) mod 256",
                    fixture_sha256={str(n): hashlib.sha256(bytes((i * 73 + 19) % 256 for i in range(n))).hexdigest()
                                    for n in args.sizes},
                    note="Wall time and max RSS include the lake env launcher; no native evaluation.")
    (out / "metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
    cases = [(route, size) for size in args.sizes for route in
             ["import-packed", "import-list", "export-packed", "export-list"]]
    rows = []
    for route, size in cases:
        for budget in args.budgets:
            stem = f"{route}-{size}-hb{budget}"
            lean_file = out / (stem + ".lean")
            lean_file.write_text(source(route, size, budget))
            stats_file = out / (stem + ".time")
            cmd = ["/usr/bin/time", "-f", "%e %M", "-o", str(stats_file),
                   lake, "env", "lean", "-M", "1024", "-s", "16384", "-R", str(out), str(lean_file)]
            start = time.monotonic()
            process = subprocess.Popen(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                                       stderr=subprocess.STDOUT, start_new_session=True)
            try:
                log, _ = process.communicate(timeout=args.timeout)
                status = "pass" if process.returncode == 0 else "fail"
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                log, _ = process.communicate()
                status = "timeout"
            if status == "pass":
                reason = ""
            elif status == "timeout":
                reason = "wall-time"
            elif "Stack overflow" in log:
                reason = "stack"
            elif "heartbeats" in log:
                reason = "heartbeats"
            elif "maximum recursion depth" in log:
                reason = "recursion"
            else:
                reason = "unexpected-error"
            elapsed = time.monotonic() - start
            (out / (stem + ".log")).write_text(log)
            stats = stats_file.read_text().strip().splitlines() if stats_file.exists() else []
            rss = stats[-1].split()[-1] if stats else ""
            rows.append(dict(route=route, octets=size, heartbeat_cap=budget, status=status, reason=reason,
                             wall_seconds=round(elapsed, 3), max_rss_kib=rss))
            print(f"{stem}: {status} {reason} ({elapsed:.3f}s)", flush=True)
            if status == "pass":
                break
    with (out / "results.csv").open("w") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    print(out / "results.csv")
    if any(row["reason"] == "unexpected-error" for row in rows):
        raise SystemExit("Unexpected Lean error: inspect the saved logs")


if __name__ == "__main__":
    main()
