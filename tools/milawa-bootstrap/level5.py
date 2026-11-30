#!/usr/bin/env python3
"""Generate, audit and replay the pinned Milawa Level 5 reference."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess

import first_switch as first
import level3
import level4


HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "level5.json").read_text())
INDEX = "Proofs/level5.events"
IMAGE = "acl2-images/level5-symmetry"
PREDECESSOR = 6823
FIDELITY_NAME = b"INSTALL-NEW-PROOFP-LEVEL5.PROOFP"
FIDELITY_FORMULA = (
    b"(POR* (PEQUAL* (LOGIC.APPEALP X) (QUOTE NIL)) "
    b"(POR* (PEQUAL* (LEVEL5.PROOFP X AXIOMS THMS ATBL) (QUOTE NIL)) "
    b"(PNOT* (PEQUAL* (LOGIC.PROVABLEP (LOGIC.CONCLUSION X) AXIOMS THMS ATBL) (QUOTE NIL)))))"
)
FIDELITY_PROOF = "Proofs/level5/thm-install-new-proofp-level5.proofp.proof"
FIDELITY = (b"(VERIFY " + FIDELITY_NAME + b" " + FIDELITY_FORMULA + b' "'
            + FIDELITY_PROOF.encode("ascii") + b'")')
SWITCH = b"(SWITCH LEVEL5.PROOFP)"
CONTROL_NAME = b"NULLARY-LAMBDA-CONGRUENCE-CONTROL"
CONTROL_PATH = "Proofs/nullary-lambda-congruence-control.proof"
CONTROL_FORMULA = b"(PEQUAL* ((LAMBDA NIL (QUOTE T))) ((LAMBDA NIL (QUOTE T))))"
CONTROL_PROOF = (b"(BUILD.LAMBDA-PEQUAL-BY-ARGS " + CONTROL_FORMULA + b" NIL (NIL (QUOTE T)))\n")
CONTROL = b"(VERIFY " + CONTROL_NAME + b" " + CONTROL_FORMULA + b' "' + CONTROL_PATH.encode() + b'")\n'
COMMAND = re.compile(rb"^\((DEFINE|VERIFY|SWITCH|SKOLEM) (\|[^|]+\||[^ )]+)")
TRACE = re.compile(rb"^(\d+) *> (DEFINE|VERIFY|SWITCH|SKOLEM) (.+)$")
PROOF_PATH = re.compile(rb' "(Proofs/level5/[a-z0-9_.$+-]+)"\)$')
TARGET = re.compile(r"^(bootstrap/level5/[^\s]+\.mpcert) : \$\(([^)]+)\)$", re.MULTILINE)


def source_pins(milawa):
    level4.check_sources(milawa)
    manifest = HERE / "level5-sources.tsv"
    first.expect_digest(manifest, PINS["source_manifest_sha256"])
    for row in manifest.read_text(encoding="ascii").splitlines():
        digest, name = row.split("\t")
        first.expect_digest(milawa / name, digest)


def dependencies(acl2):
    makefile = (acl2 / "Makefile-pdeps").read_text(encoding="ascii")
    lines = makefile.replace("\\\n", " ").splitlines()
    assignments = {}
    for line in lines:
        if " := " in line:
            key, values = line.split(" := ", 1)
            assignments[key] = values.split()
    rules = TARGET.findall(makefile)
    if len(rules) != 35 or len({target for target, _ in rules}) != 35:
        raise ValueError("expected 35 distinct Level 5 provisional targets")
    image_deps = ["acl2-images/level4-symmetry", *assignments["PCDEPS_FOR_bootstrap__level4__level4"]]
    rows = [[IMAGE, *image_deps], *([target, *assignments[key]] for target, key in rules)]
    manifest = "".join("\t".join([target, *sorted(prerequisites)]) + "\n"
                       for target, *prerequisites in rows).encode("ascii")
    reference = HERE / "level5-dependencies.tsv"
    first.expect_digest(reference, PINS["dependency_manifest_sha256"])
    if reference.read_bytes() != manifest:
        raise ValueError("upstream make dependency graph differs from the pinned graph")
    return [target for target, _ in rules]


def predecessor(milawa, work, context):
    if milawa.is_relative_to(HERE.parents[1]):
        raise ValueError("use a pinned ACL2 checkout outside the repository")
    source_pins(milawa)
    level4.audit(milawa, work, context)
    stream = (work / "through-level4-restored.events").read_bytes()
    if stream.count(b"\n") != PREDECESSOR:
        raise ValueError("unexpected Level 4 prefix length")
    return stream


def generate(milawa, work, context, jobs, env):
    if any(char.isspace() for char in str(milawa)):
        raise ValueError("use an external ACL2 checkout with a whitespace-free path")
    if jobs < 1:
        raise ValueError("--jobs must be positive")
    checked = work / "predecessor"
    checked.mkdir()
    predecessor(milawa, checked, context)
    acl2 = milawa / "ACL2"
    (milawa / "Proofs/level5").mkdir(exist_ok=True)
    options = ["make", "SHELL=/bin/bash", f"ACL2={milawa.parents[2] / 'saved_acl2'}"]
    first.run(options + ["-j1", IMAGE], acl2, work / "image.log", env)
    first.run(options + [f"-j{jobs}", *dependencies(acl2)], acl2, work / "generate.log", env)
    audit(milawa, work, context)


def index_records(raw):
    records = list(filter(None, raw.splitlines()))
    if (len(records) < 3 or records.pop() != b'(FINISH "level5")'
            or records[-2:] != [FIDELITY, SWITCH]
            or any(not command.startswith((b"(DEFINE ", b"(VERIFY ")) for command in records[:-1])):
        raise ValueError("unexpected Level 5 commands or fidelity tail")
    return records


def file_manifest(milawa, records):
    files = {INDEX}
    missing = []
    for event, record in enumerate(records[:-1], PREDECESSOR + 1):
        found = PROOF_PATH.search(record)
        if not found:
            raise ValueError(f"event {event}: invalid Level 5 proof path")
        name = found[1].decode("ascii")
        path = milawa / name
        if path.resolve() != path:
            raise ValueError(f"event {event}: refuse proof path redirect {name}")
        if not path.is_file():
            missing.append((event, name, sha256(record + b"\n").hexdigest()))
        files.add(name)
    rows = []
    for name in sorted(files - {name for _, name, _ in missing}):
        path = milawa / name
        rows.append(f"{first.sha256(path)}\t{path.stat().st_size}\t{name}\n")
    return "".join(rows).encode("ascii"), missing


def event_order(records, manifest):
    digests = {name: digest for digest, _, name in (row.split(b"\t") for row in manifest.splitlines())}
    rows = ["event\tkind\tname\tcommand_sha256\tproof\tproof_sha256\n"]
    for number, record in enumerate(records, PREDECESSOR + 1):
        kind, name = COMMAND.match(record).groups()
        found = PROOF_PATH.search(record)
        proof = found[1] if found else b"-"
        proof_digest = digests[proof] if found else b"-"
        fields = (kind, name, sha256(record + b"\n").hexdigest().encode("ascii"), proof, proof_digest)
        rows.append(f"{number}\t" + b"\t".join(fields).decode("ascii") + "\n")
    return "".join(rows).encode("ascii")


def audit(milawa, work, context):
    before = predecessor(milawa, work, context)
    raw = milawa / INDEX
    first.expect_digest(raw, PINS["raw_index_sha256"])
    records = index_records(raw.read_bytes())
    counts = Counter(COMMAND.match(record)[1].decode() for record in records)
    if counts != PINS["event_counts"]:
        raise ValueError(f"unexpected Level 5 event inventory: {counts}")
    manifest, missing = file_manifest(milawa, records)
    candidate = work / "level5-manifest.tsv"
    candidate.write_bytes(manifest)
    if missing:
        (work / "level5-missing.tsv").write_text(
            "".join(f"{event}\t{name}\t{digest}\n" for event, name, digest in missing), encoding="ascii")
        raise ValueError(f"first missing literal Level 5 proof path: {missing[0]}")
    first.expect_digest(candidate, PINS["manifest_sha256"])
    reference = HERE / "level5-reference.tsv"
    first.expect_digest(reference, PINS["manifest_sha256"])
    if reference.read_bytes() != manifest:
        raise ValueError("regenerated Level 5 manifest differs")
    order = work / "level5-event-order.tsv"
    order.write_bytes(event_order(records, manifest))
    first.expect_digest(order, PINS["event_order_sha256"])
    cumulative = work / "manifest.tsv"
    rows = cumulative.read_bytes().splitlines() + manifest.splitlines()
    cumulative.write_bytes(level4.event_bytes(sorted(rows, key=lambda row: row.split(b"\t")[2])))
    first.expect_digest(cumulative, PINS["cumulative_manifest_sha256"])

    suffix = level4.event_bytes(records)
    literal = (work / "through-level4-literal.events").read_bytes()
    outputs = {
        "level5-stage.events": suffix,
        "through-level5-literal.events": literal + suffix,
        "through-level5.events": before + suffix,
        "level5-positive.events": before + suffix + CONTROL,
        "level5-missing-fidelity.events": before + level4.event_bytes(records[:-2] + [SWITCH]),
        "level5-predecessor-control.events": before + level4.event_bytes(records[:-1]) + CONTROL,
        "level5-control.events": CONTROL,
        CONTROL_PATH: CONTROL_PROOF,
    }
    (work / "Proofs/level5").symlink_to(milawa / "Proofs/level5", target_is_directory=True)
    for name, data in outputs.items():
        path = work / name
        path.write_bytes(data)
        first.expect_digest(path, PINS["streams"][name])
    print(f"Verified {len(records)} Level 5 events and {len(manifest.splitlines())} referenced files",
          flush=True)
    return records


def inventory(milawa, work, context, env):
    audit(milawa, work, context)
    log = work / "inventory.log"
    first.run([first.SBCL, "--dynamic-space-size", "8192", "--control-stack-size", "512",
               "--script", str(HERE / "level5-inventory.lisp"), str(milawa / "milawa.lsp"),
               str(work / "level5-stage.events")], work, log, env)
    rows = log.read_bytes().splitlines(keepends=True)
    methods = b"".join(row.removeprefix(b"METHOD\t") for row in rows if row.startswith(b"METHOD\t"))
    path = work / "level5-unsupported-uses.tsv"
    path.write_bytes(b"event\tmethod\tnodes\tfirst_preorder_node\tproof\n" + methods)
    first.expect_digest(path, PINS["unsupported_uses_sha256"])


def check_trace(log, records, start):
    actual = [match.groups() for line in log.read_bytes().splitlines() if (match := TRACE.fullmatch(line))]
    expected = []
    for number, record in enumerate(records, start):
        kind, name = COMMAND.match(record).groups()
        expected.append((str(number).encode(), kind, name.strip(b"|")))
    if actual != expected:
        first_diff = next((i for i, (a, b) in enumerate(zip(actual, expected), start) if a != b),
                          start + min(len(actual), len(expected)))
        raise ValueError(f"{log}: command trace differs at {first_diff}")


def check(work, image, label, records, env, start, *, status=0, verdict=first.COMPLETE):
    first.check(work, image, label, level4.event_bytes(records), env, status=status, expected=(verdict,))
    check_trace(work / f"{label}.log", records, start)


def stage_level3_checkpoint(work, checked_level3):
    image = "level3-successor"
    first.expect_digest(checked_level3 / "manifest.tsv", level3.PINS["cumulative_manifest_sha256"])
    stream = checked_level3 / "through-level3.events"
    first.expect_digest(stream, level3.PINS["streams"]["through-level3"])
    records = stream.read_bytes().splitlines()
    check_trace(checked_level3 / "level3-prefix.log", records[4612:5656], 4613)
    switch = checked_level3 / "level3-switch.log"
    check_trace(switch, records[5656:], 5657)
    if "5659 > FINISH level3-successor" not in switch.read_text().splitlines():
        raise ValueError("expected the checked Level 3 successor handoff")
    checkpoint = work / f"{image}.sbcl"
    shutil.copyfile(checked_level3 / checkpoint.name, checkpoint)
    (work / "level3-checkpoint.sha256").write_text(
        f"{first.sha256(checkpoint)}  {checkpoint.name}\n", encoding="ascii")
    return image, 5659


def replay(milawa, work, context, case, checked_level3, env):
    audit(milawa, work, context)
    image, start = "base", 1
    if checked_level3:
        image, start = stage_level3_checkpoint(work, checked_level3)
    else:
        first.build_kernel(milawa, work, env)
    if case == "literal":
        stopped_at, _, failed_path, _ = level4.PINS["repairs"][0]
        records = (work / "through-level5-literal.events").read_bytes().splitlines()
        check(work, image, case, records[start - 1:stopped_at], env, start,
              status=1, verdict="  does not exist:")
        if f"Proofs/level4/{failed_path}" not in (work / "literal.log").read_text():
            raise ValueError("literal replay failed at an unexpected proof path")
        return
    cases = {
        "positive": (0, first.COMPLETE),
        "missing-fidelity": (1, "  The fidelity claim has not been proven"),
        "predecessor-control": (1, "  The proof was rejected"),
    }
    status, verdict = cases[case]
    commands = (work / f"level5-{case}.events").read_bytes().splitlines()
    check(work, image, case, commands[start - 1:], env, start, status=status, verdict=verdict)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("generate", "audit", "inventory", "replay"):
        command = commands.add_parser(name)
        command.add_argument("milawa", type=Path, help="local books/projects/milawa from the pinned ACL2 archive")
        command.add_argument("work", type=Path, help="empty scratch directory outside the repository")
        command.add_argument("--context", type=Path, required=True, help="local Level 4 context receipts")
        if name == "generate":
            command.add_argument("--jobs", default=4, type=int)
        if name == "replay":
            command.add_argument("--case",
                                 choices=("literal", "positive", "missing-fidelity", "predecessor-control"),
                                 required=True)
            command.add_argument("--checked-level3", type=Path, help="trusted local Level 3 replay output for controls")
    args = parser.parse_args()
    try:
        milawa, work, context = args.milawa.resolve(), first.workspace(args.work), args.context.resolve()
        if args.command == "audit":
            audit(milawa, work, context)
        elif args.command == "inventory":
            inventory(milawa, work, context, first.runtime_environment())
        elif args.command == "generate":
            generate(milawa, work, context, args.jobs, first.runtime_environment())
        else:
            if args.checked_level3 and args.case == "positive":
                parser.error("--checked-level3 is available for the literal probe and the negative controls")
            checked = args.checked_level3.resolve() if args.checked_level3 else None
            replay(milawa, work, context, args.case, checked, first.runtime_environment())
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
