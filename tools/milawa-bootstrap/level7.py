#!/usr/bin/env python3
"""Generate, audit and continuously replay the exact standalone Level 7 export."""

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

import first_switch as first
import level4
import level5
import level6

HERE = Path(__file__).resolve().parent
INDEX = "Proofs/level7.events"
IMAGE = "acl2-images/level7-symmetry"
PREDECESSOR = 8557
FIDELITY = level6.FIDELITY.replace(b"level6", b"level7").replace(b"LEVEL6", b"LEVEL7")
SWITCH = b"(SWITCH LEVEL7.PROOFP)"
CONTROL_PATH = "Proofs/split-control.proof"
CONTROL_FORMULA = level6.CONTROL_FORMULA
CONTROL_PROOF = b"(CLAUSE.SPLIT-BLDR " + CONTROL_FORMULA + b" NIL (NIL 0 0 ((QUOTE T))))\n"
CONTROL = b"(VERIFY SPLIT-CONTROL " + CONTROL_FORMULA + b' "' + CONTROL_PATH.encode() + b'")\n'
TARGET = re.compile(r"^(bootstrap/level7/[^\s]+\.mpcert) : \$\(([^)]+)\)$", re.M)
TRACKED = (
    "CLAUSE.SIMPLE-SPLIT-BLDR", "CLAUSE.SIMPLE-LIMSPLIT-BLDR",
    "CLAUSE.FACTOR-BLDR", "CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE",
)


def pins():
    return json.loads((HERE / "level7.json").read_text())


def source_pins(milawa):
    reference = HERE / "level7-sources.tsv"
    first.expect_digest(reference, pins()["source_manifest_sha256"])
    for row in reference.read_text(encoding="ascii").splitlines():
        digest, name = row.split("\t")
        first.expect_digest(milawa / name, digest)


def source_plan(milawa):
    source_pins(milawa)
    acl2 = milawa / "ACL2"
    deps = (acl2 / "Makefile-pdeps").read_text(encoding="ascii")
    assignments = dict(line.split(" := ", 1) for line in deps.replace("\\\n", " ").splitlines()
                       if " := " in line)
    rules = TARGET.findall(deps)
    if len(rules) != 19 or len({target for target, _ in rules}) != 19:
        raise ValueError("expected 19 distinct Level 7 provisional targets")
    image_deps = ["acl2-images/level6-symmetry",
                  *assignments["PCDEPS_FOR_bootstrap__level6__level6"].split()]
    rows = [[IMAGE, *image_deps], *([target, *assignments[key].split()] for target, key in rules)]
    manifest = "".join("\t".join([target, *sorted(prerequisites)]) + "\n"
                       for target, *prerequisites in rows).encode("ascii")
    reference = HERE / "level7-dependencies.tsv"
    first.expect_digest(reference, pins()["dependency_manifest_sha256"])
    if reference.read_bytes() != manifest:
        raise ValueError("upstream Level 7 make graph differs from pinned prerequisites")
    check_terminal_inventory(acl2, deps)
    return [target for target, _ in rules]


def check_terminal_inventory(acl2, deps):
    reference = HERE / "bootstrap-terminal.tsv"
    first.expect_digest(reference, pins()["bootstrap_inventory_sha256"])
    rows = ["stage\timage\texport_target\texport_index\tchecker\ttargets\n"]
    makefile = (acl2 / "Makefile").read_text(encoding="ascii")
    for i in range(7, 12):
        stage = f"level{i}"
        path = f"bootstrap/{stage}"
        book = (acl2 / path / f"{stage}.lisp").read_text(encoding="ascii")
        checker = re.search(r"\(%install-new-proofp (level\d+\.proofp)\)", book)[1]
        index = re.search(r'^\(%save-events "([^"]+)"\)', book, re.M)[1]
        targets = re.findall(rf"^{path}/[^\s]+\.mpcert : ", deps, re.M)
        image = f"acl2-images/{stage}-symmetry"
        if not re.search(rf"^{image}: acl2-images/level{i-1}-symmetry\s", makefile, re.M):
            raise ValueError(f"{stage} image no longer uses its predecessor")
        rows.append(f"{stage}\t{image}\t{path}/{stage}.mpcert\tProofs/{index}\t"
                    f"{checker.upper()}\t{len(targets)}\n")
    targets = re.findall(r"^(bootstrap/user/[^\s]+\.mpcert) : ", deps, re.M)
    if not re.search(r"^acl2-images/user-symmetry: acl2-images/level11-symmetry\s", makefile, re.M):
        raise ValueError("the user image no longer loads Level 11")
    user_books = acl2 / "bootstrap/user"
    user = (user_books / "multiply.lisp").read_text(encoding="ascii")
    load = (user_books / "make-image.lsp").read_text(encoding="ascii")
    if "%install-new-proofp" in user + load:
        raise ValueError("the user bootstrap now includes a checker switch")
    index = re.search(r'^\(%save-events "([^"]+)"\)', user, re.M)[1]
    rows.append(f"user\tacl2-images/user-symmetry\t{','.join(targets)}\tProofs/{index}\t-\t"
                f"{len(targets)}\n")
    if reference.read_text(encoding="ascii") != "".join(rows):
        raise ValueError("terminal bootstrap inventory differs from the pinned source")


def generate(milawa, work, context, jobs, env):
    if any(char.isspace() for char in str(milawa)) or jobs < 1:
        raise ValueError("expected a whitespace-free checkout path and positive job count")
    prior = work / "predecessor"
    prior.mkdir()
    level6.audit(milawa, prior, context)
    acl2 = milawa / "ACL2"
    targets = source_plan(milawa)
    (milawa / "Proofs/level7").mkdir(exist_ok=True)
    options = ["make", "SHELL=/bin/bash", f"ACL2={milawa.parents[2] / 'saved_acl2'}"]
    first.run(options + ["-j1", IMAGE], acl2, work / "image.log", env)
    first.run(options + [f"-j{jobs}", *targets], acl2, work / "generate.log", env)
    audit(milawa, work, context)


def record_export(milawa, work):
    index = milawa / INDEX
    if index.resolve() != index:
        raise ValueError(f"refuse redirected source index {index}")
    records = list(filter(None, index.read_bytes().splitlines()))
    if (len(records) < 3 or records.pop() != b'(FINISH "level7")'
            or records[-2:] != [FIDELITY, SWITCH]
            or any(not row.startswith((b"(DEFINE ", b"(VERIFY ")) for row in records[:-1])):
        raise ValueError("unexpected literal Level 7 commands or fidelity tail")
    manifest = level6.export_manifest(milawa, work, records, stage=7, predecessor=PREDECESSOR)
    return records, manifest


def streams(before, literal, records):
    suffix = level4.event_bytes(records)
    return {
        "level7-stage.events": suffix,
        "through-level7-literal.events": literal + suffix,
        "through-level7.events": before + suffix,
        "level7-positive.events": before + suffix + CONTROL,
        "level7-control.events": CONTROL,
        CONTROL_PATH: CONTROL_PROOF,
    }


def audit(milawa, work, context):
    source_pins(milawa)
    level6.audit(milawa, work, context)
    expected = pins()
    first.expect_digest(milawa / INDEX, expected["raw_index_sha256"])
    records, manifest = record_export(milawa, work)
    counts = Counter(level5.COMMAND.match(record)[1].decode("ascii") for record in records)
    if counts != expected["event_counts"]:
        raise ValueError(f"unexpected Level 7 event inventory {counts}")
    reference = HERE / "level7-reference.tsv"
    first.expect_digest(reference, expected["manifest_sha256"])
    if reference.read_bytes() != manifest:
        raise ValueError("regenerated Level 7 manifest differs")
    for name, digest in expected["audit_files"].items():
        first.expect_digest(work / name, digest)
    first.expect_digest(HERE / "level7-event-order.tsv", expected["audit_files"]["level7-event-order.tsv"])
    cumulative = work / "manifest.tsv"
    rows = cumulative.read_bytes().splitlines() + manifest.splitlines()
    cumulative.write_bytes(level4.event_bytes(sorted(rows, key=lambda row: row.split(b"\t")[2])))
    first.expect_digest(cumulative, expected["cumulative_manifest_sha256"])
    before = (work / "through-level6.events").read_bytes()
    literal = (work / "through-level6-literal.events").read_bytes()
    (work / "Proofs/level7").symlink_to(milawa / "Proofs/level7", target_is_directory=True)
    for name, data in streams(before, literal, records).items():
        path = work / name
        path.write_bytes(data)
        first.expect_digest(path, expected["streams"][name])
    print(f"Verified {len(records)} Level 7 events and {len(manifest.splitlines())} source files",
          flush=True)


def inventory(milawa, work, env):
    # The already-verified Level 6 shell contains the exact definitions
    # that decide the simple-split default and unsupported cases.
    prefix = work / "through-level6.events"
    first.expect_digest(prefix, level6.pins()["streams"][prefix.name])
    records = prefix.read_bytes().splitlines()
    shape = work / "split-shape.events"
    shape.write_bytes(level4.event_bytes([records[5681], records[5686]]))
    log = work / "inventory.log"
    first.run([first.SBCL, "--dynamic-space-size", "8192", "--control-stack-size", "512",
               "--script", str(HERE / "level6-inventory.lisp"), str(milawa / "milawa.lsp"),
               str(work / "level7-stage.events"), str(PREDECESSOR + 1), "LEVEL7.PROOFP", str(shape)],
              work, log, env)
    seen = defaultdict(list)
    split = defaultdict(list)
    uses = ["event\tmethod\tnodes\tfirst_preorder_node\tproof\n"]
    for line in log.read_text(encoding="ascii").splitlines():
        if line.startswith(("METHOD\t", "SPLIT\t")):
            kind, event, label, nodes, ordinal, proof = line.split("\t")
            group = seen if kind == "METHOD" else split
            group[label].append((int(event), int(nodes), int(ordinal), proof))
            if kind == "SPLIT" or label in TRACKED:
                uses.append(f"{event}\t{label}\t{nodes}\t{ordinal}\t{proof}\n")
    if not seen:
        raise ValueError("Level 7 reader emitted no method inventory")
    summary = ["method_or_split_scope\tproof_files\tnodes\tfirst_event\tfirst_preorder_node\tfirst_proof\n"]
    for name in sorted(set(seen) | set(split) | set(TRACKED)
                       | {"DEFAULTS", "CONDITIONAL", "DOUBLE-NEGATION"}):
        hits = seen.get(name, split.get(name, []))
        if hits:
            event, _, ordinal, proof = hits[0]
            summary.append(f"{name}\t{len(hits)}\t{sum(h[1] for h in hits)}\t{event}\t{ordinal}\t{proof}\n")
        else:
            summary.append(f"{name}\t0\t0\t-\t-\t-\n")
    for name, rows in (("level7-methods.tsv", summary), ("level7-level6-uses.tsv", uses)):
        (work / name).write_text("".join(rows), encoding="ascii")


def replay(milawa, work, checked_level3, env):
    if checked_level3:
        image, start = level6.stage_level3(work, checked_level3)
    else:
        first.build_kernel(milawa, work, env)
        image, start = "base", 1
    stream = work / "level7-positive.events"
    first.expect_digest(stream, pins()["streams"][stream.name])
    level5.check(work, image, "level7-positive", stream.read_bytes().splitlines()[start - 1:], env, start)
    print(f"Verified continuous Level 7 replay from {start} through the isolated successor appeal", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("plan").add_argument("milawa", type=Path)
    for name in ("generate", "audit", "inventory", "replay"):
        command = commands.add_parser(name)
        command.add_argument("milawa", type=Path)
        command.add_argument("work", type=Path, help="empty external scratch directory")
        command.add_argument("--context", type=Path, required=True, help="pinned Level 4 repair inputs")
        if name == "generate":
            command.add_argument("--jobs", type=int, default=4)
        if name == "replay":
            command.add_argument("--checked-level3", type=Path, help="verified local #5891 Level 3 handoff")
    args = parser.parse_args()
    try:
        milawa = args.milawa.resolve()
        if args.command == "plan":
            print(IMAGE, *source_plan(milawa), sep="\n")
            return
        env = first.runtime_environment()
        work = first.workspace(args.work)
        context = args.context.resolve()
        if args.command == "generate":
            generate(milawa, work, context, args.jobs, env)
        else:
            audit(milawa, work, context)
            if args.command == "inventory":
                inventory(milawa, work, env)
                frozen = pins()["inventory"]
                for name, digest in frozen.items():
                    first.expect_digest(work / name, digest)
                first.expect_digest(HERE / "level7-methods.tsv", frozen["level7-methods.tsv"])
            elif args.command == "replay":
                replay(milawa, work, args.checked_level3.resolve() if args.checked_level3 else None, env)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"milawa level7: {error}\n")


if __name__ == "__main__":
    main()
