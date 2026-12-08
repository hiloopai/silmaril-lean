"""Build the offline lesson from a fresh replay or its byte-identical retained files."""

import argparse
import json
import os
import subprocess
import sys
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
HARNESS = HERE.parent
REPO = HARNESS.parents[1]
sys.path.insert(0, str(HARNESS))
import replay

# SHA-256 of sorted sha256sum manifests, independent of the checkout and run paths.
SOURCE_HASH = "35abdf1e2a8c1c7045e2bfeeb4bd9b347946377fb027be79cc6d40626e7085ba"
REPLAY_HASH = "117af06de42b974a952c37b3f71eee14311c025f99d7787a60b6b8d5457e8bce"
EVIDENCE = HERE / "evidence.json"


def manifest(files):
    lines = (f"{sha256(data).hexdigest()}  {name}\n" for name, data in sorted(files.items()))
    return sha256("".join(lines).encode()).hexdigest()


def check_sources():
    paths = [REPO / "lean-toolchain", *(REPO / "Silmaril/Machine/BNIL").glob("*.lean")]
    paths.extend(HARNESS / name for name in (
        "Import.lean", "Main.lean", "Varint.lean", "lakefile.toml", "lake-manifest.json",
        "replay.sh", "replay.py", "fixtures/SHA256SUMS", "fixtures/varint", "fixtures/varint.json",
    ))
    actual = manifest({p.relative_to(REPO).as_posix(): p.read_bytes() for p in paths})
    if actual != SOURCE_HASH:
        raise ValueError(f"replay sources differ from the pinned revision (manifest {actual})")


def snapshot(trace):
    """Check loads and recover all 27 bytes, including untouched cells and scratch."""
    memory = {}
    for _, op, addr, width, value in trace:
        for i, byte in enumerate(value.to_bytes(width, "little")):
            if op == 1:
                memory[addr + i] = byte
            elif memory.get(addr + i) != byte:
                raise ValueError(f"inconsistent or uninitialized load at {addr + i:#x}")
    regions = ((replay.BUFFER, replay.BUFFER_SIZE), (replay.RESULT, replay.RESULT_SIZE),
               (replay.SCRATCH, replay.SCRATCH_SIZE))
    return [memory.get(addr + i, 256) for addr, size in regions for i in range(size)]


def scratch_test(row):
    # Two stores to disjoint scratch bytes commute in the final memory.
    a, b, *rest = row["trace"]
    if (row["input"], row["direct"], a, b) != (
        1056767, False, [0, 1, 0x3ff6, 1, 255], [0, 1, 0x3ff7, 1, 191]
    ):
        raise ValueError("scratch example changed")
    swapped = dict(row, trace=[b, a, *rest])
    replay.check_contract(swapped)
    if snapshot(swapped["trace"]) != snapshot(row["trace"]):
        raise ValueError("scratch swap changed the final memory")
    try:
        replay.compare(row, swapped, "scratch swap")
    except ValueError as exc:
        if str(exc) != f"scratch swap: event 0 expected {a}, got {b}":
            raise
        print(f"Rejected {exc}")
        return
    raise ValueError("comparator accepted reordered scratch stores")


def case(row):
    return dict(
        input=str(row["input"]), direct=row["direct"], bytes=row["encoded"],
        put=row["put"], get=row["get"], len=row["len"], decoded=str(row["decoded"]),
        events=[dict(phase=("encode", "decode", "measure")[phase], op=("load", "store")[op],
                     addr=addr, width=width, value=str(value))
                for phase, op, addr, width, value in row["trace"]],
    )


def read_replay(root):
    """Hash the same bytes we parse, including emitted sources and wire padding."""
    files = {"reference.json": (root / "reference.json").read_bytes()}
    for tier in replay.TIERS:
        for pattern in ("model.sail", "*.mlir", "*.stdout"):
            for path in (root / tier).glob(pattern):
                files[f"{tier}/{path.name}"] = path.read_bytes()
    actual = manifest(files)
    if actual != REPLAY_HASH:
        raise ValueError(f"missing, changed or stale replay files (manifest {actual})")
    return files


def capture(root):
    files = read_replay(root)
    reference = json.loads(files["reference.json"])
    baseline = reference["llil"]
    for row in baseline:
        replay.check_contract(row)
    replay.negative_test(baseline)
    scratch_test(baseline[7])

    trials = events = 0
    for tier in replay.TIERS:
        sail = replay.read_sail(files[f"{tier}/sail.stdout"].decode(),
                                replay.SNAPSHOT_SIZE, len(replay.PHASE_TAGS))
        for i, (row, ref, native) in enumerate(zip(baseline, reference[tier], sail, strict=True)):
            replay.compare(row, ref, f"{tier}/Lean case {i}")
            veir = replay.read_veir(files[f"{tier}/{i}.veir.stdout"].decode(),
                                    replay.PHASE_TAGS, replay.SNAPSHOT_SIZE)
            memory = snapshot(row["trace"])
            for engine, wire in (("Sail", native), ("VeIR", veir)):
                where = f"{tier}/{engine} case {i}"
                observed = replay.observation(row["input"], row["direct"], *wire)
                replay.compare(row, observed, where)
                if wire[2] != memory:
                    raise ValueError(f"{where}: memory snapshot differs from trace")
            trials += 1
            events += len(row["trace"])
    if (len(baseline), trials, events) != (37, 111, 2199):
        raise ValueError(f"unexpected replay totals: {len(baseline)} cases, {trials} trials, {events} events")

    # Contiguous lines of the pinned emission, including the original indentation.
    return dict(
        cases=[case(row) for row in baseline],
        verification=dict(tiers=replay.TIERS, engines=["Lean BNIL", "Sail", "VeIR"],
                          trials=trials, events=events),
        snippets=dict(sail="\n".join(files["llil/model.sail"].decode().splitlines()[76:81]),
                      veir="\n".join(files["llil/7.mlir"].decode().splitlines()[1937:1943])),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifacts", type=Path, help="reuse a retained bnil-varint.* directory")
    parser.add_argument("--check", action="store_true", help="compare evidence.json without writing")
    args = parser.parse_args()
    check_sources()
    if args.artifacts:
        data = capture(args.artifacts)
    else:
        with TemporaryDirectory() as tmp:
            subprocess.run([HARNESS / "replay.sh"], check=True, env=dict(os.environ, BNIL_ARTIFACT_DIR=tmp))
            (root,) = Path(tmp).glob("bnil-varint.*")
            data = capture(root)

    # Keep one compact object per case so diffs isolate individual traces.
    text = json.dumps(data, separators=(",", ":")).replace('},{"input":', '},\n{"input":')
    content = (text + "\n").encode()
    if args.check:
        if EVIDENCE.read_bytes() != content:
            raise ValueError("evidence.json is stale or damaged")
    else:
        with TemporaryDirectory(dir=HERE) as tmp:
            staged = Path(tmp) / EVIDENCE.name
            staged.write_bytes(content)
            staged.replace(EVIDENCE)
    print(f"{'Checked' if args.check else 'Wrote'} {EVIDENCE.name}  sha256 {sha256(content).hexdigest()}")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        raise SystemExit(f"Evidence capture failed: {exc}") from exc
