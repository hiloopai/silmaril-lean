"""Check the pinned Lean lifts against the SQLite wire and raw trace for all UInt64."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess

import z3 as z

from walk import (
    BUFFER, CODEC_FUEL, ENTRY_PC, IMAGE_SIZE, LENGTH_FUEL, RESULT, RSP, SCRATCH,
    X, Walk, bv, byte, require, witness,
)

ROOT = Path(__file__).resolve().parents[1]
# SHA-256 of the entire exported packet arrays in compact JSON, including padding.
PINS = {
    "length": "556bdfcf1db8557875daa36b54c8148f3a8a568cdab354672c834590d8a86b0a",
    "codec": "61fabbad769903f44b0b80bb4a52fc6b69a5ac25ae1e2e98e5b79740f9cf6249",
}
CUTS = [0] + [2**i for i in range(7, 64, 7)] + [2**64]
BANDS = [[lo, end - 1] for lo, end in zip(CUTS, CUTS[1:])]


def export():
    for directory in (ROOT, ROOT / "codec"):
        subprocess.run(["sha256sum", "-c", "SHA256SUMS"], cwd=directory, check=True)
    prefix = "+Silmaril.Machine.Ghidra.Varint."
    subprocess.run(["lake", "build", "--wfail", prefix + "Checks", prefix + "Codec.Checks"],
                   cwd=ROOT, check=True)
    run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                          "paths/Export.lean"], cwd=ROOT, stdout=subprocess.PIPE, text=True)
    if run.returncode:
        raise RuntimeError(run.stdout)
    data = json.loads(run.stdout)
    for key, want in {
        "bands": BANDS,
        "layout": [BUFFER, RESULT, RSP],
        "entries": [ENTRY_PC[k] for k in ("put", "helper", "get")],
        "budgets": [LENGTH_FUEL, CODEC_FUEL],
        "initial": Walk(0).snapshot(),
    }.items():
        require(data[key] == want, f"unexpected {key}")
    for name, pin in PINS.items():
        packets = data[name]
        compact = json.dumps(packets, separators=(",", ":")).encode()
        require(hashlib.sha256(compact).hexdigest() == pin, f"{name} export changed")
        data[name] = {pc: (size, ops) for pc, size, ops in packets}
        require(len(data[name]) == len(packets), "duplicate PC")
    return data


def expected(count, helper):
    """Construct bytes directly from x, independently of the executed accesses."""
    n = min(count, 9)
    tail = 8 if n == 9 else 7
    wire = [z.Concat(bv(1, 1), z.Extract(i + 6, i, X))
            for i in reversed(range(tail, tail + 7 * (n - 1), 7))]
    wire.append(z.ZeroExt(8 - tail, z.Extract(tail - 1, 0, X)))
    cells = [None] * IMAGE_SIZE
    cells[BUFFER:BUFFER + n] = wire
    writes = [["store", "buffer", BUFFER + i, 1, b] for i, b in enumerate(wire)]
    if n == 9 or (not helper and n <= 2):
        events = writes[::-1]
    else:
        cells[SCRATCH:SCRATCH + n] = wire[::-1]

        def scratch(kind, i, value):
            return [kind, "scratch", SCRATCH + i, 1, value]

        events = [scratch("store", i, b | 128) for i, b in enumerate(reversed(wire))]
        # PC 59 clears the continuation bit, then reads for SF, ZF and PF.
        events += [scratch("load", 0, wire[-1] | 128), scratch("store", 0, wire[-1])]
        events += [scratch("load", 0, wire[-1]) for _ in range(3)]
        for i, b in enumerate(wire):
            events += [scratch("load", n - 1 - i, b), writes[i]]
    put = {"base": 0, "bytes": cells.copy(), "events": events.copy()}
    cells[RESULT:RESULT + 8] = [byte(X, i) for i in range(8)]
    events += [["load", "buffer", BUFFER + i, 1, b] for i, b in enumerate(wire)]
    events.append(["store", "result", RESULT, 8, X])
    return {"returns": [bv(n, 32), bv(n, 8), bv(count, 32)], "put": put,
            "final": {"base": 0, "bytes": cells, "events": events}}


def differences(a, b):
    """Structural mismatches (including absent bytes) are unconditional violations."""
    if isinstance(a, dict) and isinstance(b, dict) and a.keys() == b.keys():
        for k in a:
            yield from differences(a[k], b[k])
    elif isinstance(a, list) and isinstance(b, list) and len(a) == len(b):
        for left, right in zip(a, b):
            yield from differences(left, right)
    elif z.is_bv(a) and z.is_bv(b):
        yield a != b
    elif type(a) is not type(b) or isinstance(a, (dict, list)) or a != b:
        yield z.BoolVal(True)


def concrete(obj, model):
    if isinstance(obj, dict):
        return {k: concrete(v, model) for k, v in obj.items()}
    if isinstance(obj, list):
        return [concrete(v, model) for v in obj]
    return model.eval(obj).as_long() if z.is_bv(obj) else obj


def compare(sample, helper, word, walk, outcome):
    model = witness(word)
    require(z.is_true(model.eval(z.And(walk.guards + walk.addresses))),
            f"concrete path mismatch at {word}")
    got = dict(helper=helper, word=word, **concrete(outcome, model))
    require(sample == got, f"Lean observation mismatch at {word}, helper={helper}")


def violations(walk, outcome, spec):
    require(walk.guards and len(walk.addresses) == len(outcome["final"]["events"]) > 0,
            "missing path checks")
    return {
        "guard": z.Not(z.And(walk.guards)),
        "address": z.Not(z.And(walk.addresses)),
        "observation": z.Or(list(differences(outcome, spec))),
    }


class Queries:
    def __init__(self):
        self.script = []
        self.answers = []

    def check(self, label, formula, want):
        solver = z.SolverFor("QF_BV")
        solver.add(formula)
        self.script.append(f"; {label}\n(reset)\n(set-logic QF_BV)\n"
                           f"{solver.sexpr()}\n(check-sat)\n")
        answer = solver.check()
        if answer != want:
            detail = solver.model() if answer == z.sat else solver.reason_unknown()
            raise ValueError(f"{label}: expected {want}, got {answer} {detail}")
        self.answers.append(str(want) + "\n")


def band(lo, hi):
    return z.And(z.UGE(X, lo), z.ULE(X, hi))


def endpoints(lo, hi):
    return [lo, (lo + hi) // 2, hi]


def paths(data, queries):
    ranges = [band(lo, hi) for lo, hi in BANDS]
    queries.check("gap", z.Not(z.Or(ranges)), z.unsat)
    overlaps = [z.And(r, s) for i, r in enumerate(ranges) for s in ranges[:i]]
    queries.check("overlap", z.Or(overlaps), z.unsat)
    samples = iter(data["samples"])
    guards = addresses = 0
    for count, (lo, hi) in enumerate(BANDS, 1):
        for helper in (False, True):
            label = f"{'helper' if helper else 'put'} {lo}..{hi}"
            within = band(lo, hi)
            queries.check(label + " nonempty", within, z.sat)
            walk = Walk(lo)
            got = walk.replay(data["codec"], data["length"], helper)
            bad = violations(walk, got, expected(count, helper))
            # Never assume guards, address equalities, or the result of another query.
            for kind, diff in bad.items():
                queries.check(label + " " + kind, z.And(within, diff), z.unsat)
            for word in endpoints(lo, hi):
                compare(next(samples), helper, word, walk, got)
            guards += len(walk.guards)
            addresses += len(walk.addresses)
    require(next(samples, None) is None, "extra samples")
    print(f"20 paths, {guards} guards, {addresses} data addresses, 60 Lean observations")


def controls(data, queries):
    cases = [
        (205, False, 2, 137, "guard", X == 137),
        (59, True, 2, 137, "address", X & 127 == 9),
        (128, True, 9, 2**56 + 37, "observation", X == 2**56 + 37),
    ]
    for edit, (pc, helper, count, word, kind, trigger) in zip(data["controls"], cases, strict=True):
        at, size, ops = edit["packet"]
        codec = data["codec"].copy()
        require(at == pc and size == codec[pc][0] and ops != codec[pc][1], "bad edit")
        codec[pc] = (size, ops)
        lo, hi = BANDS[count - 1]
        within = band(lo, hi)
        walk = Walk(lo)
        got = walk.replay(codec, data["length"], helper)
        bad = violations(walk, got, expected(count, helper))
        label = f"PC {pc} {kind}"
        queries.check(label + " detected", z.And(within, bad[kind]), z.sat)
        # Require exactly the intended violation on the low endpoint's path.
        wrong = [z.Xor(bad[kind], trigger)] + [v for k, v in bad.items() if k != kind]
        queries.check(label + " exact trigger", z.And(within, z.Or(wrong)), z.unsat)
        # The edit evades the three ordinary witnesses in its band.
        for seed in endpoints(lo, hi):
            sample = next(s for s in data["samples"] if s["helper"] == helper and s["word"] == seed)
            compare(sample, helper, seed, walk, got)
        # Re-walk at the trigger. A divergent seed path cannot predict this outcome.
        for name, code in [("original", data["codec"]), ("changed", codec)]:
            actual = Walk(word)
            result = actual.replay(code, data["length"], helper)
            compare(edit[name], helper, word, actual, result)
        before, after = edit["original"], edit["changed"]
        require(before != after and before["returns"] == after["returns"], label)
        if pc == 59:
            # This control is invisible to a caller-byte or return-only comparison.
            for stage in ("put", "final"):
                require(before[stage]["bytes"] == after[stage]["bytes"], label)
                require(before[stage]["events"] != after[stage]["events"], label)
        print(f"{label} control detected and replayed in Lean at {word}")


def observation_controls(data, queries):
    # Corrupt only the specification. Can any two-byte helper run still match?
    lo, hi = BANDS[1]
    got = Walk(lo).replay(data["codec"], data["length"], True)
    reordered = expected(2, True)
    reads = reordered["final"]["events"]
    reads[-3], reads[-2] = reads[-2], reads[-3]
    initialized = expected(2, True)
    initialized["put"]["bytes"][BUFFER + 2] = bv(0, 8)
    for label, spec in [("swapped get reads", reordered), ("unwritten zero", initialized)]:
        same = z.Not(z.Or(list(differences(got, spec))))
        queries.check(label, z.And(band(lo, hi), same), z.unsat)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="write replay.smt2 and replay.expected here")
    args = parser.parse_args()
    data = export()
    queries = Queries()
    paths(data, queries)
    controls(data, queries)
    observation_controls(data, queries)
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        (args.out / "replay.smt2").write_text("".join(queries.script))
        (args.out / "replay.expected").write_text("".join(queries.answers))
    print(f"Z3 {z.get_version_string()} checked {len(queries.answers)} queries")


if __name__ == "__main__":
    main()
