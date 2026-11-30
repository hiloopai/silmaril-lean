#!/usr/bin/env python3
"""Run the native standalone reader with benign synthetic buffers and GNU time."""

import argparse
import csv
from pathlib import Path
from runpy import run_path
from statistics import median
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
IPC = run_path(str(HERE / "check.py"))
KIB = 1024
MIB = 1024 * KIB
BLOCK_CAP = 4096
HISTORY_CAP = 512 * MIB


def write_batch(directory, name, pieces, rows):
    ranges, body = IPC["place"](pieces)
    record = IPC["record_metadata"]([(rows, 0)] * 3, ranges, len(body), rows=rows)
    for suffix, data in [("schema", IPC["schema_metadata"]()), ("record", record), ("body", body)]:
        (directory / f"{name}.{suffix}").write_bytes(data)
    return len(body)


def write_case(directory, name, frame, declared):
    pieces = [b"", b"", b"", IPC["length_word"](-1, bytes(4)), b"", b"",
              IPC["length_word"](declared, frame)]
    return write_batch(directory, name, pieces, 0)


def fixtures(directory):
    lengths = {}
    block = IPC["zstd_block"]
    # Both descriptors have the same first two headers. The suffix is a
    # deliberately unused zero pad within the descriptor, beyond the last bit.
    magic = bytes.fromhex("28b52ffd")
    prefix = magic + b"\0\x68" + block(1, 4, b"\x2a") + block(0, 0, last=True)
    for name, size in [("history-small", 256 * KIB), ("history-large", 8 * MIB)]:
        lengths[name] = write_case(directory, name, prefix + bytes(size - len(prefix)), 4)
    for name, count in [("empty-at-cap", BLOCK_CAP), ("empty-over-cap", BLOCK_CAP + 1),
                        ("empty-many", 256 * KIB)]:
        frame = magic + b"\x20\0" + block(0, 0) * (count - 1) + block(0, 0, last=True)
        lengths[name] = write_case(directory, name, frame, 0)
    # A raw frame with known xxHash trailer exercises admitted list storage
    # and checksum work. PyArrow independently verifies the exact output.
    for name, size, checksum in [("raw-checksum-small", 256 * KIB, "2ca26a41"),
                                 ("raw-checksum-near-cap", MIB - 64, "0d013dfa")]:
        data = (bytes(range(256)) * ((size + 255) // 256))[:size]
        frame = magic + bytes([0xa4]) + size.to_bytes(4, "little")
        for start in range(0, size, 128 * KIB):
            payload = data[start:start + 128 * KIB]
            frame += block(0, len(payload), payload, last=start + len(payload) == size)
        frame += bytes.fromhex(checksum)
        assert IPC["pa"].Codec("zstd").decompress(frame, size).to_pybytes() == data
        lengths[name] = write_case(directory, name, frame, size)
    # Exercise allocations made after Zstd and the expansion preflight.
    def literal(data):
        return IPC["length_word"](-1, data)

    rows = MIB // 3
    values = literal(bytes(4 * rows))
    lengths["typed-cells"] = write_batch(directory, "typed-cells",
        [b"", values, b"", literal(bytes(4 * (rows + 1))), b"", b"", values], rows)
    lengths["literal-utf8-at-cap"] = write_batch(directory, "literal-utf8-at-cap",
        [b"", literal(bytes(4)), b"", literal(bytes(4) + (2 * MIB).to_bytes(4, "little")),
         literal(b"x" * (2 * MIB)), b"", literal(bytes(4))], 1)
    return lengths


def measure(executable, directory, name, mode, history_cap, expected, limit=60):
    metrics = directory / "time.tsv"
    result = subprocess.run(
        ["/usr/bin/time", "-f", "%M\t%U\t%S\t%e", "-o", metrics, executable,
         "--resource", directory, name, mode, str(history_cap)],
        capture_output=True, text=True, timeout=limit, check=True,
    )
    actual = IPC["canonical_error"](result.stdout)
    assert actual == expected, (name, mode, actual, expected)
    rss, user, system, wall = map(float, metrics.read_text().strip().split("\t"))
    return (int(rss), user + system, wall)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--reader", type=Path, default=ROOT / ".lake/build/bin/arrow_ipc_zstd_resource")
    parser.add_argument("--baseline", type=Path, help="optional reader built from the baseline revision")
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    sizes = fixtures(args.directory)
    common_cases = [
        ("history-small", "load", 7, str(sizes["history-small"]), 3),
        ("history-small", "read", 7, "historyWorkLimit 8 7", 3),
        ("history-large", "load", 7, str(sizes["history-large"]), 3),
        ("history-large", "read", 7, "historyWorkLimit 8 7", 3),
        ("empty-at-cap", "read", 0, "ok", 3),
        ("raw-checksum-small", "read", HISTORY_CAP, "ok", 3),
        ("typed-cells", "read", HISTORY_CAP, "ok", 3),
        ("literal-utf8-at-cap", "read", HISTORY_CAP, "ok", 3),
    ]
    revised_cases = [
        ("history-large", "read", HISTORY_CAP, f"bufferBytesLimit 6 {8 * MIB + 4} {2 * MIB}", 3),
        ("empty-over-cap", "read", 0, "blockLimit 4097 4096", 3),
        ("empty-many", "read", 0, "blockLimit 4097 4096", 3),
        ("raw-checksum-near-cap", "read", HISTORY_CAP, "ok", 3),
    ]
    baseline_cases = [(name, "read", 0, "ok", 3) for name in ("empty-over-cap", "empty-many")]
    variants = [("revised", args.reader.resolve(), common_cases + revised_cases)]
    if args.baseline:
        variants.append(("baseline", args.baseline.resolve(), common_cases + baseline_cases))

    results = {}
    with (args.directory / "resource.tsv").open("w", newline="") as output:
        writer = csv.writer(output, delimiter="\t", lineterminator="\n")
        writer.writerow(["revision", "case", "mode", "history_cap", "body_bytes", "outcome", "run",
                         "peak_rss_kib", "cpu_seconds", "wall_seconds"])
        for revision, executable, cases in variants:
            for name, mode, cap, expected, count in cases:
                samples = []
                for run in range(1, count + 1):
                    rss, cpu, wall = measure(executable, args.directory, name, mode, cap, expected)
                    samples.append(rss)
                    writer.writerow([revision, name, mode, cap, sizes[name], expected, run, rss,
                                     f"{cpu:.2f}", f"{wall:.2f}"])
                results[revision, name, mode, cap] = median(samples)

    def overhead(revision, name):
        return results[revision, name, "read", 7] - results[revision, name, "load", 7]

    # Allow 16 MiB of allocator and process variation. One 64-bit Lean List
    # cons per byte would exceed this margin several times over.
    large = overhead("revised", "history-large")
    small = overhead("revised", "history-small")
    assert large < 16 * KIB and large - small < 16 * KIB, (small, large)
    assert results["revised", "history-large", "read", HISTORY_CAP] - \
        results["revised", "history-large", "load", 7] < 16 * KIB
    if args.baseline:
        assert overhead("baseline", "history-large") > 64 * KIB
    print(args.directory / "resource.tsv")


if __name__ == "__main__":
    main()
