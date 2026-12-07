"""Run the generated backends and compare their complete observation records."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import subprocess
from time import perf_counter


BUFFER = 0x1000
RESULT = 0x2000
SCRATCH = 0x3FF6
CAPACITY = 48
TIERS = ("llil", "mlil_ssa", "hlil_ssa")


def in_range(addr, width, base, size):
    return width > 0 and base <= addr and addr + width <= base + size


def analyze_trace(trace, put):
    offsets = []
    bad_writes = 0
    scratch_ok = True
    for phase, op, addr, width, payload in trace:
        if phase not in (0, 1, 2) or op not in (0, 1) or not 1 <= width <= 8:
            raise ValueError(f"invalid event header: {phase, op, width}")
        if not 0 <= payload < 1 << (8 * width):
            raise ValueError(f"payload exceeds access width: {width, payload}")
        if phase == 0:
            buf = in_range(addr, width, BUFFER, 9)
            scratch = in_range(addr, width, SCRATCH, 10)
            if op == 1 and buf:
                offsets.extend(range(addr - BUFFER, addr - BUFFER + width))
            else:
                scratch_ok &= scratch
                if op == 1 and not scratch:
                    bad_writes += width
    return dict(
        writeCount=len(offsets),
        writeMin=min(offsets, default=0),
        writeMax=max(offsets, default=0),
        writeOob=bad_writes,
        coverage=sorted(offsets) == list(range(put)),
        scratch=scratch_ok,
    )


def observation(word, direct, trap, put, got, decoded, reported, stats, encoded, trace):
    expected_stats = analyze_trace(trace, put) if 0 <= put <= 9 else None
    if expected_stats is None:
        raise ValueError(f"invalid encoder count: {put}")
    if list(expected_stats.values())[:4] != stats:
        raise ValueError(f"returned write bounds {stats} disagree with the trace: {expected_stats}")
    return dict(
        input=word, direct=direct, trapped=bool(trap), put=put, get=got, decoded=decoded,
        len=reported, encoded=encoded, trace=trace, **expected_stats,
    )


def read_sail(text):
    current = None
    summary = None
    trace, encoded = [], []
    outputs = []
    for line in text.splitlines():
        match line.split(","):
            case ["case", word, direct] if current is None and direct in ("0", "1"):
                current = (int(word, 16), direct == "1")
                summary = None
                trace, encoded = [], []
            case ["event", phase, op, addr, width, value] if current and summary is None:
                trace.append([int(phase), int(op), int(addr, 16), int(width), int(value, 16)])
            case ["result", put, got, decoded, reported, count, low, high] if current and summary is None:
                summary = (int(put), int(got), int(decoded, 16), int(reported),
                           [int(count), int(low), int(high), 0])
            case ["byte", byte] if current and summary:
                encoded.append(int(byte, 16))
            case ["end"] if current and summary:
                outputs.append(observation(*current, 0, *summary, encoded, trace))
                current = None
            case _:
                raise ValueError(f"unexpected Sail output: {line!r}")
    if current is not None:
        raise ValueError("truncated Sail output")
    return outputs


def read_veir(text, word, direct):
    # VeIR returns exit zero for UB. The entire result must match the i64 wire format.
    marker = re.fullmatch(r"Program output: #\[([^\n]*)\]\n?", text)
    if marker is None:
        raise ValueError(f"expected a VeIR result, got {text[:500]!r}")
    items = marker[1].split(", ")
    if len(items) != 19 + CAPACITY * 3 or any(
        re.fullmatch(r"0x[0-9a-fA-F]{16}#64", item) is None for item in items
    ):
        raise ValueError("bad VeIR result shape or width")
    wire = [int(item[2:-3], 16) for item in items]
    trap, put, got, decoded, reported = wire[:5]
    if trap > 1 or not 0 <= put <= 9 or wire[18] > CAPACITY:
        raise ValueError("invalid VeIR result header")
    trace = []
    for i in range(wire[18]):
        header, addr, payload = wire[19 + i * 3 : 22 + i * 3]
        trace.append([header >> 9, (header >> 8) & 1, addr, header & 255, payload])
    return observation(word, direct, trap, put, got, decoded, reported, wire[5:9],
                       wire[9:9 + put], trace)


def compare(expected, actual, where):
    if expected == actual:
        return
    for key, value in expected.items():
        observed = actual.get(key)
        if value == observed:
            continue
        if key == "trace" and observed is not None:
            for index, (a, b) in enumerate(zip(value, observed)):
                if a != b:
                    raise ValueError(f"{where}: event {index} expected {a}, got {b}")
            raise ValueError(f"{where}: expected {len(value)} events, got {len(observed)}")
        raise ValueError(f"{where}: {key} expected {value!r}, got {observed!r}")
    raise ValueError(f"{where}: unexpected observation fields")


def negative_test(samples):
    good = next(row for row in samples if row["put"] == 8)
    idx = [i for i, event in enumerate(good["trace"]) if event[2] >= SCRATCH]
    mutations = {}
    for name, field in (("decoded value", "decoded"), ("byte count", "get"), ("write bounds", "writeMax")):
        bad = deepcopy(good)
        bad[field] ^= 1
        mutations[name] = bad
    reordered = deepcopy(good)
    a, b = idx[:2]
    reordered["trace"][a], reordered["trace"][b] = reordered["trace"][b], reordered["trace"][a]
    mutations["reordered scratch event"] = reordered
    dropped = deepcopy(good)
    dropped["trace"].pop(idx[-1])
    mutations["dropped scratch event"] = dropped
    for name, bad in mutations.items():
        try:
            compare(good, bad, name)
        except ValueError:
            continue
        raise ValueError(f"negative comparator test accepted {name}")
    return list(mutations)


def independent_bytes(word):
    if word >= 1 << 56:
        return [((word >> shift) & 127) | 128 for shift in range(57, 7, -7)] + [word & 255]
    count = max(1, (word.bit_length() + 6) // 7)
    return [((word >> (7 * i)) & 127) | (128 if i else 0) for i in range(count - 1, -1, -1)]


def check_contract(row):
    word = row["input"]
    data = independent_bytes(word)
    n = len(data)
    reported = 10 if word >= 1 << 63 else n
    if (row["trapped"] or row["encoded"] != data or (row["put"], row["get"], row["len"], row["decoded"])
            != (n, n, reported, word)):
        raise ValueError(f"codec contract failed for {word:#018x}")
    if not row["coverage"] or not row["scratch"] or row["writeOob"] != 0:
        raise ValueError(f"memory contract failed for {word:#018x}")
    expected_stats = analyze_trace(row["trace"], n)
    if any(row[key] != val for key, val in expected_stats.items()):
        raise ValueError(f"trace and summary disagree for {word:#018x}")
    encoded, decoded, measured = ([e for e in row["trace"] if e[0] == i] for i in range(3))
    put_events = 3 * n + 2 if 3 <= n <= 8 else n
    reads = [[1, 0, BUFFER + i, 1, byte] for i, byte in enumerate(data)]
    if len(encoded) != put_events or decoded != reads + [[1, 1, RESULT, 8, word]] or measured:
        raise ValueError(f"memory event contract failed for {word:#018x}")


def execute(command, cwd, log, timeout=60):
    start = perf_counter()
    process = subprocess.run(command, cwd=cwd, text=True, capture_output=True, timeout=timeout)
    elapsed = perf_counter() - start
    log.write_text(process.stdout)
    log.with_suffix(".stderr").write_text(process.stderr)
    if process.returncode != 0:
        raise ValueError(f"{command[0]} failed in {cwd}:\n{process.stderr[:4000]}\n{process.stdout[:500]}")
    return process.stdout, elapsed


def replay_sail(dir_path, sail, cc, library):
    log = dir_path / "sail-compile.log"
    _, emit_time = execute([sail, "--no-color", "-c", "-o", "model", "model.sail"], dir_path, log)
    _, link_time = execute([cc, "-std=gnu11", "-O2", f"-I{library}", "model.c",
                            *(str(library / source) for source in
                              ("sail.c", "rts.c", "elf.c", "sail_failure.c")),
                            "-o", "sail-model", "-lgmp", "-lz"], dir_path,
                           dir_path / "gcc.log", timeout=120)
    stdout, run_time = execute(["./sail-model"], dir_path, dir_path / "sail.stdout")
    return read_sail(stdout), (emit_time, link_time, run_time)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("sail")
    parser.add_argument("veir")
    parser.add_argument("--cc", default="gcc")
    parser.add_argument("--jobs", type=int, default=min(12, os.cpu_count() or 1))
    options = parser.parse_args()
    root = options.output.resolve()
    oracle = json.loads((root / "reference.json").read_text())
    baseline = oracle["llil"]
    if (len(baseline) != 37 or len({r["input"] for r in baseline if not r["direct"]}) != 34
            or len([r for r in baseline if r["direct"]]) != 3):
        raise ValueError("wrong replay domain")
    for row in baseline:
        check_contract(row)
    failures = negative_test(baseline)
    for tier in TIERS:
        if len(oracle[tier]) != len(baseline):
            raise ValueError(f"{tier} has an incomplete trial domain")
        for index, (first, other) in enumerate(zip(baseline, oracle[tier])):
            compare(first, other, f"{tier}/reference cross-tier case {index}")
    library = Path(subprocess.check_output([options.sail, "--dir"], text=True).strip()) / "lib"

    def trial(job):
        tier, i, ref = job
        path = root / tier
        stdout, elapsed = execute([options.veir, f"{i}.mlir"], path, path / f"{i}.veir.stdout")
        where = f"{tier}/VeIR case {i} input={ref['input']:#018x} direct={ref['direct']}"
        compare(ref, read_veir(stdout, ref["input"], ref["direct"]), where)
        return tier, i, elapsed

    start = perf_counter()
    jobs = [(tier, i, r) for tier in TIERS for i, r in enumerate(oracle[tier])]
    with ThreadPoolExecutor(max_workers=3) as sail_pool, ThreadPoolExecutor(max_workers=options.jobs) as veir_pool:
        sail_tasks = [sail_pool.submit(replay_sail, root / tier, options.sail, options.cc, library)
                      for tier in TIERS]
        veir_tasks = list(veir_pool.map(trial, jobs))
        for tier, task in zip(TIERS, sail_tasks):
            rows, timing = task.result()
            if len(rows) != len(baseline):
                raise ValueError(f"{tier}/Sail returned {len(rows)} cases")
            for i, (expected, result) in enumerate(zip(oracle[tier], rows)):
                compare(expected, result, f"{tier}/Sail case {i} input={expected['input']:#018x}")
            laps = sorted(elapsed for label, _, elapsed in veir_tasks if label == tier)
            print(f"{tier}: Lean/Sail {len(rows)}/{len(rows)}, Lean/VeIR {len(laps)}/{len(rows)}, "
                  f"Sail generate/link/run {timing[0]:.3f}/{timing[1]:.3f}/{timing[2]:.3f}s, "
                  f"VeIR median/max wall {laps[len(laps)//2]:.3f}/{laps[-1]:.3f}s")

    lengths = sorted({r["put"] for r in baseline if not r["direct"]})
    scratch = [e for r in baseline for e in r["trace"] if in_range(e[2], e[3], SCRATCH, 10)]
    max_events = max(len(r["trace"]) for r in baseline)
    print(f"Domain: 34 unsigned inputs across lengths {lengths}, plus 3 direct-helper trials per tier")
    print("Cross-tier agreement: all 37 cases, including ordered memory events")
    print("Output bounds: exactly [0, putRet) in every trial, zero out-of-bounds writes")
    print(f"Scratch per tier: {len(scratch)} ordered accesses, all in [0x3ff6, 0x4000), "
          f"max {max_events} total events in one trial")
    for word in ((1 << 63) - 1, 1 << 63):
        result = next(row for row in baseline if row["input"] == word and not row["direct"])
        print(f"{word:#018x}: put={result['put']} get={result['get']} len={result['len']} "
              f"bytes={bytes(result['encoded']).hex(' ')}")
    print("Negative comparator checks caught: " + ", ".join(failures))
    print(f"Backend replay wall: {perf_counter() - start:.3f}s. Mismatches: 0")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        raise SystemExit(f"BNIL replay failed: {exc}") from exc
