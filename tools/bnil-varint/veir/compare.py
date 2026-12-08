"""Compare the pinned interpreter's entire i64 result with the typed execution."""

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from statistics import median
import os
import subprocess
import sys
import tempfile
from time import perf_counter


def run(path):
    start = perf_counter()
    completed = subprocess.run([sys.argv[1], path], capture_output=True, text=True, timeout=60)
    elapsed = perf_counter() - start
    # UB can have exit status zero. Require a full well-formed result, including
    # all padded trace slots and initialized or unwritten snapshot cells.
    words = path.with_suffix(".wire").read_text().split()
    expected = "Program output: #[" + ", ".join(f"0x{int(w):016x}#64" for w in words) + "]\n"
    if completed.returncode or completed.stdout != expected:
        raise ValueError(f"{path.name}: exit {completed.returncode}, "
                         f"stderr {completed.stderr[:500]!r}, output {completed.stdout[:500]!r}")
    return elapsed


def main():
    with tempfile.TemporaryDirectory(prefix="bnil-veir-") as output:
        subprocess.run([".lake/build/bin/bnil-veir-replay", "../fixtures/varint.json", output], check=True)
        files = sorted(Path(output).glob("*.mlir"))
        fixtures = {f"{tier}-{i}" for tier in ("llil", "mlil_ssa", "hlil_ssa") for i in range(37)}
        if not fixtures.issubset({path.stem for path in files}) or len(files) == len(fixtures):
            raise ValueError("incomplete fixture or smoke test domain")
        start = perf_counter()
        with ThreadPoolExecutor(max_workers=int(os.getenv("BNIL_JOBS", "12"))) as pool:
            laps = list(pool.map(run, files))
        print(f"VeIR matched all {len(fixtures)} fixture trials and {len(files) - len(fixtures)} "
              f"additional cases in {perf_counter() - start:.3f}s "
              f"(median {median(laps):.3f}s, max {max(laps):.3f}s).")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        raise SystemExit(f"VeIR replay failed: {exc}") from exc
