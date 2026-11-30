#!/usr/bin/env python3
"""Extend the audited Milawa bootstrap through the Level 3 switch."""

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess

import first_switch as first


PINS = json.loads((first.HERE / "level3.json").read_text())
STAGE_INDEX = "Proofs/level3.events"
FIDELITY = b"(VERIFY INSTALL-NEW-PROOFP-LEVEL3.PROOFP "
SWITCH = b"(SWITCH LEVEL3.PROOFP)"
CONTROL = b'(VERIFY REFLEXIVITY-CONTROL (PEQUAL* X X) "Proofs/reflexivity-control.proof")\n'
CONTROL_PROOF = b"(BUILD.REFLEXIVITY (PEQUAL* X X))\n"


def audit(milawa, work):
    level2_audit = work / "level2-audit"
    level2_audit.mkdir()
    predecessor = first.audit(milawa, level2_audit)
    reference = first.HERE / "level3-reference.tsv"
    first.expect_digest(reference, PINS["manifest_sha256"])
    names = set()
    total = 0
    for row in reference.read_text(encoding="ascii").splitlines():
        digest, size, name = row.split("\t")
        path = (milawa / name).resolve()
        if (not path.is_relative_to(milawa / "Proofs") or name in names
                or (name != STAGE_INDEX and not path.is_relative_to(milawa / "Proofs/level3"))):
            raise ValueError(f"invalid Level 3 manifest path {name!r}")
        if path.stat().st_size != int(size):
            raise ValueError(f"{name}: byte count differs from manifest")
        first.expect_digest(path, digest)
        names.add(name)
        total += int(size)

    events = list(filter(None, (milawa / STAGE_INDEX).read_bytes().splitlines()))
    if events.pop() != b'(FINISH "level3")':
        raise ValueError("unexpected Level 3 checkpoint")
    switches = [index for index, event in enumerate(events) if event.startswith(b"(SWITCH ")]
    if (len(events) != PINS["stage_events"] or switches != [len(events) - 1]
            or events[-1] != SWITCH or not events[-2].startswith(FIDELITY)):
        raise ValueError("unexpected Level 3 switch tail")
    referenced = {STAGE_INDEX}
    for event in events:
        if event.startswith((b"(DEFINE ", b"(VERIFY ")):
            match = re.search(rb' "(Proofs/level3/[^"]+)"\)$', event)
            if match is None:
                raise ValueError("Level 3 definition or theorem is missing its proof path")
            referenced.add(match[1].decode("ascii"))
    if referenced != names:
        raise ValueError("manifest does not cover exactly the Level 3 events and their proofs")

    stage_negative = events[:-2] + events[-1:]
    for label, records in (
        ("level3-stage", events),
        ("level3-stage-missing-fidelity", stage_negative),
        ("through-level3", predecessor + events),
        ("through-level3-missing-fidelity", predecessor + stage_negative),
    ):
        stream = work / f"{label}.events"
        stream.write_bytes(b"\n".join(records) + b"\n")
        first.expect_digest(stream, PINS["streams"][label])
    rows = (level2_audit / "manifest.tsv").read_bytes().splitlines() + reference.read_bytes().splitlines()
    manifest = work / "manifest.tsv"
    manifest.write_bytes(b"\n".join(sorted(rows, key=lambda row: row.split(b"\t")[2])) + b"\n")
    first.expect_digest(manifest, PINS["cumulative_manifest_sha256"])
    print(f"Verified {len(names)} Level 3 files ({total} bytes) and {len(events)} events", flush=True)
    return len(predecessor), events


def generate(milawa, work, jobs, env):
    if milawa.is_relative_to(first.HERE.parents[1]):
        raise ValueError("generate into an ACL2 checkout outside the repository")
    if any(char.isspace() for char in str(milawa)):
        raise ValueError("the upstream Makefile requires a checkout path without whitespace")
    if jobs < 1:
        raise ValueError("--jobs must be positive")
    beforehand = work / "level2-audit-before"
    beforehand.mkdir()
    first.audit(milawa, beforehand)
    root = milawa.parents[2]
    acl2 = milawa / "ACL2"
    (milawa / "Proofs/level3").mkdir(exist_ok=True)
    make = ["make", "SHELL=/bin/bash", f"ACL2={root / 'saved_acl2'}", f"-j{jobs}"]
    first.run(make + ["acl2-images/level3-symmetry"], acl2, work / "level3-image.log", env)
    targets = re.findall(r"^(bootstrap/level3/[^\s]+\.mpcert) :",
                         (acl2 / "Makefile-pdeps").read_text(), re.MULTILINE)
    if len(targets) != 10 or len(set(targets)) != 10:
        raise ValueError("expected ten Level 3 provisional certification targets")
    first.run(make + targets, acl2, work / "level3-build.log", env)
    audit(milawa, work)


def replay(milawa, checked_level2, work, env):
    start, events = audit(milawa, work)
    first.expect_digest(checked_level2 / "manifest.tsv", first.PINS["reference"]["manifest_sha256"])
    first.expect_digest(checked_level2 / "first-switch.events", first.PINS["reference"]["first_switch_sha256"])
    trace = (checked_level2 / "first-switch.log").read_text().splitlines()
    if not all(line in trace for line in ("4611> VERIFY INSTALL-NEW-PROOFP-LEVEL2.PROOFP",
                                         "4612 > SWITCH LEVEL2.PROOFP", "4613 > FINISH successor")):
        raise ValueError("expected the accepted predecessor trace from first_switch.py replay")
    image = work / "level2.sbcl"
    shutil.copyfile(checked_level2 / "successor.sbcl", image)
    (work / "level2-checkpoint.sha256").write_text(first.sha256(image) + "  level2.sbcl\n")
    (work / "Proofs").mkdir()
    for stage in (*first.STAGES, "level3"):
        (work / "Proofs" / stage).symlink_to(milawa / "Proofs" / stage, target_is_directory=True)
    proof = work / "Proofs/reflexivity-control.proof"
    proof.write_bytes(CONTROL_PROOF)
    control = work / "reflexivity-control.events"
    control.write_bytes(CONTROL)
    first.expect_digest(proof, PINS["control_proof_sha256"])
    first.expect_digest(control, PINS["control_event_sha256"])

    switch_index = start + len(events)
    fidelity_index = switch_index - 1
    first.check(work, "level2", "level3-prefix",
                b"\n".join(events[:-2]) + b'\n(FINISH "level3-predecessor")\n',
                env, expected=(f"{fidelity_index} > FINISH level3-predecessor",))
    first.check(work, "level3-predecessor", "level3-switch",
                events[-2] + b"\n" + SWITCH + b'\n(FINISH "level3-successor")\n',
                env, expected=(f"{fidelity_index}> VERIFY INSTALL-NEW-PROOFP-LEVEL3.PROOFP",
                               f"{switch_index} > SWITCH LEVEL3.PROOFP",
                               f"{switch_index + 1} > FINISH level3-successor"))
    first.check(work, "level3-predecessor", "level3-missing-fidelity", SWITCH + b"\n", env, status=1,
                expected=(f"{fidelity_index} > SWITCH LEVEL3.PROOFP", "  The fidelity claim has not been proven"))
    first.check(work, "level3-predecessor", "level3-predecessor-control", CONTROL, env, status=1,
                expected=(f"{fidelity_index}> VERIFY REFLEXIVITY-CONTROL", "  The proof was rejected"))
    first.check(work, "level3-successor", "level3-successor-control", CONTROL, env,
                expected=(f"{switch_index + 1}> VERIFY REFLEXIVITY-CONTROL", first.COMPLETE))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    for action in ("generate", "audit", "replay"):
        sub = actions.add_parser(action)
        sub.add_argument("milawa", type=Path, help="local books/projects/milawa built by first_switch.py")
        sub.add_argument("work", type=Path, help="empty scratch directory outside the repository")
        if action == "generate":
            sub.add_argument("--jobs", type=int, default=6)
        if action == "replay":
            sub.add_argument("--checked-level2", type=Path, required=True,
                             help="trusted local output of first_switch.py replay")
    args = parser.parse_args()
    try:
        work = first.workspace(args.work)
        milawa = args.milawa.resolve()
        if args.action == "audit":
            audit(milawa, work)
        elif args.action == "generate":
            generate(milawa, work, args.jobs, first.runtime_environment())
        else:
            replay(milawa, args.checked_level2.resolve(), work, first.runtime_environment())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
