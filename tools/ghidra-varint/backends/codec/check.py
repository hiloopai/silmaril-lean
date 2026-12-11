#!/usr/bin/env python3
"""Replay the SQLite codec in both IRs and cross-feed their outputs."""

import argparse
from contextlib import nullcontext
import json
from pathlib import Path
import subprocess
import tempfile

from codec_program import load, require

HERE = Path(__file__).resolve().parent


def run(*args, cwd=HERE):
    subprocess.run(args, cwd=cwd, check=True)


def rows(path):
    with path.open(encoding="utf-8") as stream:
        return [json.loads(line) for line in stream]


def compare(where, expected, actual):
    """Compare JSON values without coercing e.g. true or 1.0 to 1."""
    require(type(actual) is type(expected), f"{where} has the wrong type")
    if isinstance(expected, dict):
        require(actual.keys() == expected.keys(), f"{where} has unexpected fields")
        for key in expected:
            compare(f"{where}.{key}", expected[key], actual[key])
    elif isinstance(expected, list):
        require(len(actual) == len(expected),
                f"{where} has length {len(actual)}, expected {len(expected)}")
        for i, (want, got) in enumerate(zip(expected, actual, strict=True)):
            compare(f"{where}[{i}]", want, got)
    elif expected != actual:
        raise ValueError(f"{where} is {actual}, expected {expected}")


def coverage(graph, observations):
    successors = {}
    for b in graph["blocks"]:
        op, *args = b["exit"]
        successors[b["pc"]] = args[1:] if op == "branch" else args
    reached = set()
    todo = [0, 192, 272]
    while todo:
        pc = todo.pop()
        if pc not in reached:
            reached.add(pc)
            todo.extend(successors[pc])
    edges = {(pc, dst) for pc in reached for dst in successors[pc]}
    seen, taken = set(), set()
    for case in observations:
        pcs = [step[0] for step in case["trace"]]
        seen.update(pcs)
        taken.update(zip(pcs, pcs[1:]))
    require(seen == reached, f"instruction coverage mismatch {seen ^ reached}")
    require(taken == edges, f"edge coverage mismatch {taken ^ edges}")
    print(f"Covered all {len(reached)} reachable IMARKs and {len(edges)} edges", flush=True)


def replay(out, suite, backend, oracle):
    src = out / f"{suite}.json"
    ir = out / suite
    ir.mkdir(exist_ok=True)
    dst = out / f"{suite}.{backend}.jsonl"
    run(f"{backend}/run.sh", src, dst, ir)
    actual = rows(dst)
    compare(f"{suite}/{backend}", oracle, actual)
    steps = sum(len(r["trace"]) for r in actual)
    faults = sum("fault" in r for r in actual)
    print(f"{suite}/{backend} matched {len(actual)} cases, {steps} IMARKs, {faults} faults",
          flush=True)
    return actual


def cross(out, graph, results, writer, reader):
    # The next invocation consumes the other tool's actual bytes, initialized
    # cells and event prefix. The oracle is read only for comparison.
    writes = [(q, r) for q, r in zip(graph["cases"], results, strict=True)
              if q["pc"] != 272 and "fault" not in r]
    cases = [{"pc": 272, "fuel": 133, "x": 0, "layout": q["layout"],
              "base": r["base"], "bytes": r["bytes"], "events": r["events"]}
             for q, r in writes]
    suite = f"{writer}-to-{reader}"
    src = out / f"{suite}.json"
    src.write_text(json.dumps(dict(graph, cases=cases), separators=(",", ":")) + "\n",
                   encoding="utf-8")
    reads = replay(out, suite, reader, rows(out / "roundtrip.expected.jsonl"))
    for i, ((q, written), final) in enumerate(zip(writes, reads, strict=True)):
        result = q["layout"][1] - final["base"]
        require(final["value"] == written["value"] and result >= 0 and
                final["bytes"][result:result + 8] == list(q["x"].to_bytes(8, "little")),
                f"{suite}[{i}] did not recover the input word and count")


def check(out, lean_only):
    run("sha256sum", "-c", "SHA256SUMS", cwd=HERE.parents[1] / "codec")
    run("lake", "build", "--wfail", "+Silmaril.Machine.Ghidra.Backends.Codec.Checks",
        "+Silmaril.Machine.Ghidra.Varint.Codec.Trials")
    run("lake", "env", "lean", "-DwarningAsError=true", "--run", "Cases.lean", out)
    for suite in ("codec", "mutations"):
        graph = load(out / f"{suite}.json")
        oracle = rows(out / f"{suite}.expected.jsonl")
        require(graph["profile"] == suite and len(graph["cases"]) == len(oracle),
                f"incorrect profile or case count in {suite}")
        print(f"{suite} has {len(oracle)} Lean cases", flush=True)
        if suite == "codec":
            coverage(graph, oracle)
        if lean_only:
            continue
        for writer, reader in (("sail", "veir"), ("veir", "sail")):
            actual = replay(out, suite, writer, oracle)
            if suite == "codec":
                cross(out, graph, actual, writer, reader)
    if not lean_only:
        for suite, name in (("veir-to-sail", "model.sail"), ("sail-to-veir", "program.mlir")):
            require((out / suite / name).read_bytes() == (out / "codec" / name).read_bytes(),
                    f"{suite} changed the codec program")
        run("sail/prove.sh", out / "codec")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-only", action="store_true", help="skip both external toolchains")
    parser.add_argument("--out", type=Path, help="keep inputs, traces and IR in a new directory")
    args = parser.parse_args()
    if args.out:
        args.out.mkdir(parents=True)
    with (nullcontext(args.out) if args.out else tempfile.TemporaryDirectory()) as directory:
        check(Path(directory).resolve(), args.lean_only)


if __name__ == "__main__":
    main()
