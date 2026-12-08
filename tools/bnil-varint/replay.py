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
BUFFER_SIZE = 9
RESULT_SIZE = 8
SCRATCH_SIZE = 10
SNAPSHOT_SIZE = BUFFER_SIZE + RESULT_SIZE + SCRATCH_SIZE
CAPACITY = 48
PHASE_TAGS = (0, 1, 2)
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
            buf = in_range(addr, width, BUFFER, BUFFER_SIZE)
            scratch = in_range(addr, width, SCRATCH, SCRATCH_SIZE)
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


def observation(word, direct, trap, returns, memory, trace):
    if trap:
        raise ValueError(f"backend trapped on {word:#018x}, direct={direct}")
    put, got, reported = returns
    if not 0 <= put <= BUFFER_SIZE:
        raise ValueError(f"invalid encoder count: {put}")
    encoded = memory[:put]
    result_bytes = memory[BUFFER_SIZE:BUFFER_SIZE + RESULT_SIZE]
    if 256 in encoded or 256 in result_bytes:
        raise ValueError(f"uninitialized output bytes for {word:#018x}, direct={direct}")
    decoded = int.from_bytes(bytes(result_bytes), "little")
    return dict(
        input=word, direct=direct, trapped=False, put=put, get=got, decoded=decoded,
        len=reported, encoded=encoded, trace=trace, **analyze_trace(trace, put),
    )


def read_sail(text, memory_size, return_count):
    returns = None
    trace = []
    outputs = []
    for line in text.splitlines():
        match line.split(","):
            case ["event", tag, op, addr, width, value] if returns is None:
                trace.append([int(tag), int(op), int(addr, 16), int(width), int(value, 16)])
            case ["trial", index, *values] if returns is None and int(index) == len(outputs):
                returns = [int(value) for value in values]
                if len(returns) != return_count or any(not 0 <= n < 1 << 64 for n in returns):
                    raise ValueError(f"bad Sail trial record: {line!r}")
            case ["mem", index, *values] if returns is not None and int(index) == len(outputs):
                memory = [256 if value == "-" else int(value, 16) for value in values]
                if len(memory) != memory_size or any(
                    value != "-" and not 0 <= byte <= 255 for value, byte in zip(values, memory)
                ):
                    raise ValueError(f"bad Sail memory snapshot: {line!r}")
                outputs.append((0, returns, memory, trace))
                returns = None
                trace = []
            case _:
                raise ValueError(f"unexpected Sail output: {line!r}")
    if returns is not None or trace:
        raise ValueError("truncated Sail output")
    return outputs


def read_veir(text, tags, memory_size, capacity=CAPACITY):
    # VeIR returns exit zero for UB. The entire result must match the i64 wire format.
    marker = re.fullmatch(r"Program output: #\[([^\n]*)\]\n?", text)
    if marker is None:
        raise ValueError(f"expected a VeIR result, got {text[:500]!r}")
    items = marker[1].split(", ")
    mem_start = 1 + len(tags)
    trace_len_slot = mem_start + memory_size
    if len(items) != trace_len_slot + 1 + capacity * 3 or any(
        re.fullmatch(r"0x[0-9a-fA-F]{16}#64", item) is None for item in items
    ):
        raise ValueError("bad VeIR result shape or width")
    wire = [int(item[2:-3], 16) for item in items]
    trap = wire[0]
    returns = wire[1:mem_start]
    memory = wire[mem_start:trace_len_slot]
    trace_len = wire[trace_len_slot]
    if trap > 1 or trace_len > capacity or any(byte > 256 for byte in memory):
        raise ValueError("invalid VeIR result header or memory snapshot")
    trace = []
    for i in range(trace_len):
        start = trace_len_slot + 1 + i * 3
        header, addr, payload = wire[start:start + 3]
        invocation = header >> 9
        if invocation >= len(tags):
            raise ValueError(f"invalid VeIR event invocation: {invocation}")
        trace.append([tags[invocation], (header >> 8) & 1, addr, header & 255, payload])
    return trap, returns, memory, trace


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
    return read_sail(stdout, SNAPSHOT_SIZE, len(PHASE_TAGS)), (emit_time, link_time, run_time)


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
        wire = read_veir(stdout, PHASE_TAGS, SNAPSHOT_SIZE)
        compare(ref, observation(ref["input"], ref["direct"], *wire), where)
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
                observed = observation(expected["input"], expected["direct"], *result)
                compare(expected, observed, f"{tier}/Sail case {i} input={expected['input']:#018x}")
            laps = sorted(elapsed for label, _, elapsed in veir_tasks if label == tier)
            print(f"{tier}: Lean/Sail {len(rows)}/{len(rows)}, Lean/VeIR {len(laps)}/{len(rows)}, "
                  f"Sail generate/link/run {timing[0]:.3f}/{timing[1]:.3f}/{timing[2]:.3f}s, "
                  f"VeIR median/max wall {laps[len(laps)//2]:.3f}/{laps[-1]:.3f}s")

    lengths = sorted({r["put"] for r in baseline if not r["direct"]})
    scratch = [e for r in baseline for e in r["trace"] if in_range(e[2], e[3], SCRATCH, SCRATCH_SIZE)]
    max_events = max(len(r["trace"]) for r in baseline)
    print(f"Domain: 34 unsigned inputs across lengths {lengths}, plus 3 direct-helper trials per tier")
    events = sum(len(row["trace"]) for row in baseline)
    print(f"Cross-tier agreement: {len(baseline) * len(TIERS)} trials and "
          f"{events * len(TIERS):,} ordered memory events ({events} per tier)")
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
