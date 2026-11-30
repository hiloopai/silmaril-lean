#!/usr/bin/env python3
"""Generate and verify the pinned standalone Milawa Level 6 reference."""

import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess

import first_switch as first
import level4
import level5

HERE = Path(__file__).resolve().parent
INDEX = "Proofs/level6.events"
IMAGE = "acl2-images/level6-symmetry"
PREDECESSOR = 8099
STAGE_COUNT = 458
FIDELITY = level5.FIDELITY.replace(b"level5", b"level6").replace(b"LEVEL5", b"LEVEL6")
SWITCH = b"(SWITCH LEVEL6.PROOFP)"
CONTROL_PATH = "Proofs/simple-split-control.proof"
CONTROL_FORMULA = b"(PNOT* (PEQUAL* (QUOTE T) (QUOTE NIL)))"
CONTROL_PROOF = (b"(CLAUSE.SIMPLE-SPLIT-BLDR " + CONTROL_FORMULA
                 + b" ((CLAUSE.OBVIOUS-TERM-BLDR " + CONTROL_FORMULA + b")) ((QUOTE T)))\n")
CONTROL = (b"(VERIFY SIMPLE-SPLIT-CONTROL " + CONTROL_FORMULA
           + b' "' + CONTROL_PATH.encode("ascii") + b'")\n')
TARGET = re.compile(r"^(bootstrap/level6/[^\s]+\.mpcert) : \$\(([^)]+)\)$", re.M)
LEVEL3_CORE = "08b687cafcfbfca784e63a9c6ae720968923f6a65ad135efcc60fd5c56c4444f"
TRACKED = (
    "RW.EQTRACE-BLDR", "RW.EQTRACE-CONTRADICTION-BLDR",
    "CLAUSE.UPDATE-CLAUSE-BLDR", "CLAUSE.UPDATE-CLAUSE-IFF-BLDR",
    "CLAUSE.DISJOINED-UPDATE-CLAUSE-BLDR", "CLAUSE.LIMSPLIT-CUTOFF-BLDR-NICE",
)


def pins():
    return json.loads((HERE / "level6.json").read_text())


def source_pins(milawa):
    reference = HERE / "level6-sources.tsv"
    first.expect_digest(reference, pins()["source_manifest_sha256"])
    for row in reference.read_text(encoding="ascii").splitlines():
        digest, name = row.split("\t")
        first.expect_digest(milawa / name, digest)


def dependencies(acl2):
    text = (acl2 / "Makefile-pdeps").read_text(encoding="ascii")
    assignments = dict(line.split(" := ", 1) for line in text.replace("\\\n", " ").splitlines()
                       if " := " in line)
    rules = TARGET.findall(text)
    if len(rules) != 22 or len({target for target, _ in rules}) != 22:
        raise ValueError("expected 22 distinct Level 6 provisional targets")
    image_deps = ["acl2-images/level5-symmetry",
                  *assignments["PCDEPS_FOR_bootstrap__level5__level5"].split()]
    rows = [[IMAGE, *image_deps], *([target, *assignments[key].split()] for target, key in rules)]
    manifest = "".join("\t".join([target, *sorted(prerequisites)]) + "\n"
                       for target, *prerequisites in rows).encode("ascii")
    reference = HERE / "level6-dependencies.tsv"
    first.expect_digest(reference, pins()["dependency_manifest_sha256"])
    if reference.read_bytes() != manifest:
        raise ValueError("upstream Level 6 make graph differs from pinned prerequisites")
    return [target for target, _ in rules]


def generate(milawa, work, context, jobs, env):
    if any(char.isspace() for char in str(milawa)) or jobs < 1:
        raise ValueError("expected a whitespace-free checkout path and positive job count")
    source_pins(milawa)
    prior = work / "predecessor"
    prior.mkdir()
    level5.audit(milawa, prior, context)
    acl2 = milawa / "ACL2"
    (milawa / "Proofs/level6").mkdir(exist_ok=True)
    options = ["make", "SHELL=/bin/bash", f"ACL2={milawa.parents[2] / 'saved_acl2'}"]
    first.run(options + ["-j1", IMAGE], acl2, work / "image.log", env)
    first.run(options + [f"-j{jobs}", *dependencies(acl2)], acl2, work / "generate.log", env)
    audit(milawa, work, context)


def index_records(raw):
    rows = list(filter(None, raw.splitlines()))
    if (len(rows) != STAGE_COUNT + 1 or rows.pop() != b'(FINISH "level6")'
            or rows[-2:] != [FIDELITY, SWITCH]
            or any(not row.startswith((b"(DEFINE ", b"(VERIFY ")) for row in rows[:-1])):
        raise ValueError("unexpected literal Level 6 commands or fidelity tail")
    return rows


def export_manifest(milawa, work, records, *, stage=6, predecessor=PREDECESSOR):
    """Record every literal export entry before reporting absent proof paths."""
    label = f"level{stage}"
    index_name = f"Proofs/{label}.events"
    switch = f"(SWITCH LEVEL{stage}.PROOFP)".encode("ascii")
    proof_path = re.compile(rb' "(Proofs/' + label.encode("ascii") + rb'/[a-z0-9_.$+-]+)"\)$')
    references = defaultdict(list)
    rows = ["event\tkind\tname\tcommand_sha256\tproof\tproof_sha256\n"]
    absent = ["event\tproof\tcommand_sha256\n"]
    file_rows = {}
    for event, command in enumerate(records, predecessor + 1):
        kind, name = level5.COMMAND.match(command).groups()
        digest = sha256(command + b"\n").hexdigest()
        proof, proof_digest = "-", "-"
        if command != switch:
            match = proof_path.search(command)
            if not match:
                raise ValueError(f"event {event}: invalid literal Level {stage} proof path")
            proof = match[1].decode("ascii")
            references[proof].append(event)
            path = milawa / proof
            if path.resolve() != path:
                raise ValueError(f"event {event}: refuse redirected source proof path {proof}")
            if path.is_file():
                if proof not in file_rows:
                    file_rows[proof] = f"{first.sha256(path)}\t{path.stat().st_size}\t{proof}\n"
                proof_digest = file_rows[proof].split("\t", 1)[0]
            else:
                absent.append(f"{event}\t{proof}\t{digest}\n")
        rows.append(f"{event}\t{kind.decode()}\t{name.decode()}\t{digest}\t{proof}\t{proof_digest}\n")
    index = milawa / index_name
    file_rows[index_name] = f"{first.sha256(index)}\t{index.stat().st_size}\t{index_name}\n"
    manifest = "".join(file_rows[name] for name in sorted(file_rows)).encode("ascii")
    (work / f"{label}-manifest.tsv").write_bytes(manifest)
    (work / f"{label}-event-order.tsv").write_text("".join(rows), encoding="ascii")
    (work / f"{label}-missing.tsv").write_text("".join(absent), encoding="ascii")
    duplicates = [(path, events) for path, events in sorted(references.items()) if len(events) > 1]
    (work / f"{label}-duplicate-paths.tsv").write_text(
        "proof\tevents\n" + "".join(path + "\t" + ",".join(map(str, events)) + "\n"
                                  for path, events in duplicates), encoding="ascii")
    if len(absent) > 1:
        raise ValueError(f"{len(absent) - 1} missing Level {stage} proof references; first {absent[1].strip()}")
    return manifest


def record_export(milawa, work):
    path = milawa / INDEX
    if path.resolve() != path:
        raise ValueError(f"refuse redirected source index {path}")
    records = index_records(path.read_bytes())
    return records, export_manifest(milawa, work, records)


def streams(before, literal, records):
    suffix = level4.event_bytes(records)
    return {
        "level6-stage.events": suffix,
        "through-level6-literal.events": literal + suffix,
        "through-level6.events": before + suffix,
        "level6-positive.events": before + suffix + CONTROL,
        "level6-missing-fidelity.events": before + level4.event_bytes(records[:-2] + [SWITCH]),
        "level6-predecessor-control.events": before + level4.event_bytes(records[:-1]) + CONTROL,
        "level6-control.events": CONTROL,
        CONTROL_PATH: CONTROL_PROOF,
    }


def audit(milawa, work, context):
    source_pins(milawa)
    level5.audit(milawa, work, context)
    expected = pins()
    first.expect_digest(milawa / INDEX, expected["raw_index_sha256"])
    records, manifest = record_export(milawa, work)
    counts = Counter(level5.COMMAND.match(record)[1].decode("ascii") for record in records)
    if counts != expected["event_counts"]:
        raise ValueError(f"unexpected Level 6 event inventory {counts}")
    reference = HERE / "level6-reference.tsv"
    first.expect_digest(reference, expected["manifest_sha256"])
    if reference.read_bytes() != manifest:
        raise ValueError("regenerated Level 6 manifest differs")
    first.expect_digest(work / "level6-event-order.tsv", expected["event_order_sha256"])
    cumulative = work / "manifest.tsv"
    rows = cumulative.read_bytes().splitlines() + manifest.splitlines()
    cumulative.write_bytes(level4.event_bytes(sorted(rows, key=lambda row: row.split(b"\t")[2])))
    first.expect_digest(cumulative, expected["cumulative_manifest_sha256"])
    before = (work / "through-level5.events").read_bytes()
    literal = (work / "through-level5-literal.events").read_bytes()
    (work / "Proofs/level6").symlink_to(milawa / "Proofs/level6", target_is_directory=True)
    for name, data in streams(before, literal, records).items():
        path = work / name
        path.write_bytes(data)
        first.expect_digest(path, expected["streams"][name])
    print(f"Verified {len(records)} Level 6 events and {len(manifest.splitlines())} source files",
          flush=True)
    return records


def inventory(milawa, work, env):
    log = work / "inventory.log"
    first.run([first.SBCL, "--dynamic-space-size", "8192", "--control-stack-size", "512",
               "--script", str(HERE / "level6-inventory.lisp"), str(milawa / "milawa.lsp"),
               str(work / "level6-stage.events")], work, log, env)
    summary = defaultdict(list)
    uses = ["event\tmethod\tnodes\tfirst_preorder_node\tproof\n"]
    for line in log.read_text(encoding="ascii").splitlines():
        if line.startswith("METHOD\t"):
            _, event, method, nodes, ordinal, proof = line.split("\t")
            summary[method].append((int(event), int(nodes), int(ordinal), proof))
            if method in TRACKED:
                uses.append(f"{event}\t{method}\t{nodes}\t{ordinal}\t{proof}\n")
    if not summary:
        raise ValueError("empty method inventory")
    methods = ["method\tproof_files\tnodes\tfirst_event\tfirst_preorder_node\tfirst_proof\n"]
    for method in sorted(summary.keys() | set(TRACKED)):
        hits = summary[method]
        if hits:
            event, _, ordinal, proof = hits[0]
            count = sum(nodes for _, nodes, _, _ in hits)
            methods.append(f"{method}\t{len(hits)}\t{count}\t{event}\t{ordinal}\t{proof}\n")
        else:
            methods.append(f"{method}\t0\t0\t-\t-\t-\n")
    files = {"level6-methods.tsv": methods, "level6-unsupported-uses.tsv": uses}
    for name, rows in files.items():
        (work / name).write_text("".join(rows), encoding="ascii")
        expected = pins()["inventory"][name]
        first.expect_digest(work / name, expected)
    first.expect_digest(HERE / "level6-methods.tsv", pins()["inventory"]["level6-methods.tsv"])


def checkpoint_trace(log, records, start, label):
    level5.check_trace(log, records, start)
    handoff = f"{start + len(records)} > FINISH {label}"
    if log.read_text(encoding="ascii").splitlines().count(handoff) != 1:
        raise ValueError(f"{log}: expected the exact FINISH handoff {handoff}")


def save_checkpoint(work, input_image, label, records, env, start):
    first.check(work, input_image, label,
                level4.event_bytes(records) + f'(FINISH "{label}")\n'.encode("ascii"), env,
                expected=(f"{start + len(records)} > FINISH {label}",))
    checkpoint_trace(work / f"{label}.log", records, start)
    if not (work / f"{label}.sbcl").is_file():
        raise ValueError(f"{label}: no standalone checkpoint was saved")


def level5_checkpoint_receipt(work, start):
    if start not in (1, 5659):
        raise ValueError("expected a base or trusted Level 3 replay")
    label = "level5-successor"
    log = work / f"{label}.log"
    stream = work / "through-level5.events"
    first.expect_digest(stream, level5.PINS["streams"][stream.name])
    first.expect_digest(work / "manifest.tsv", level5.PINS["cumulative_manifest_sha256"])
    records = stream.read_bytes().splitlines()
    checkpoint_trace(log, records[start - 1:], start, label)
    return {
        "start": start,
        "through": PREDECESSOR,
        "stream_sha256": first.sha256(stream),
        "trace_sha256": first.sha256(log),
        "input_core_sha256": first.sha256(work / ("base.sbcl" if start == 1 else "level3-successor.sbcl")),
        "core_sha256": first.sha256(work / f"{label}.sbcl"),
    }


def stage_level3(work, checked_level3):
    first.expect_digest(checked_level3 / "level3-successor.sbcl", LEVEL3_CORE)
    return level5.stage_level3_checkpoint(work, checked_level3)


def checkpoint(milawa, work, context, checked_level3, env):
    level5.audit(milawa, work, context)
    if checked_level3:
        image, start = stage_level3(work, checked_level3)
    else:
        first.build_kernel(milawa, work, env)
        image, start = "base", 1
    records = (work / "through-level5.events").read_bytes().splitlines()
    save_checkpoint(work, image, "level5-successor", records[start - 1:], env, start)
    receipt = level5_checkpoint_receipt(work, start)
    (work / "level5-checkpoint.json").write_text(json.dumps(receipt, indent=2) + "\n")


def stage_level5(work, trusted):
    receipt = json.loads((trusted / "level5-checkpoint.json").read_text())
    if receipt != level5_checkpoint_receipt(trusted, receipt["start"]):
        raise ValueError("checked local Level 5 checkpoint differs from its run receipt")
    if receipt["start"] == 5659 and receipt["input_core_sha256"] != LEVEL3_CORE:
        raise ValueError("Level 5 checkpoint lacks the pinned Level 3 handoff")
    label = "level5-successor"
    image = work / f"{label}.sbcl"
    shutil.copyfile(trusted / image.name, image)
    first.expect_digest(image, receipt["core_sha256"])
    (work / "level5-input-checkpoint.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return label


def controls(work, records, trusted, env):
    image = stage_level5(work, trusted)
    start = PREDECESSOR + 1
    common, fidelity, switch = records[:-2], records[-2], records[-1]
    cut = "before-level6-fidelity"
    save_checkpoint(work, image, cut, common, env, start)
    next_event = start + len(common)
    core = work / f"{cut}.sbcl"
    digest = first.sha256(core)
    (work / "control-checkpoint.json").write_text(json.dumps({
        "through": next_event - 1,
        "records_sha256": sha256(level4.event_bytes(common)).hexdigest(),
        "trace_sha256": first.sha256(work / f"{cut}.log"),
        "core_sha256": digest,
    }, indent=2) + "\n")
    cases = (
        ("positive", [fidelity, switch, CONTROL.rstrip(b"\n")], 0, first.COMPLETE),
        ("missing-fidelity", [switch], 1, "  The fidelity claim has not been proven"),
        ("predecessor-control", [fidelity, CONTROL.rstrip(b"\n")], 1, "  The proof was rejected"),
    )
    for case, suffix, status, verdict in cases:
        first.expect_digest(core, digest)
        full = (work / f"level6-{case}.events").read_bytes().splitlines()
        if suffix != full[next_event - 1:]:
            raise ValueError(f"unexpected branch of the control stream {case}")
        level5.check(work, cut, case, suffix, env, next_event, status=status, verdict=verdict)


def replay(milawa, work, records, checked_level3, literal, env):
    if checked_level3:
        image, start = stage_level3(work, checked_level3)
    else:
        first.build_kernel(milawa, work, env)
        image, start = "base", 1
    if literal:
        stop, _, path, _ = level4.PINS["repairs"][0]
        rows = (work / "through-level6-literal.events").read_bytes().splitlines()
        level5.check(work, image, "literal", rows[start - 1:stop], env, start,
                     status=1, verdict="  does not exist:")
        if f"Proofs/level4/{path}" not in (work / "literal.log").read_text():
            raise ValueError("unexpected literal proof path failure")
    else:
        positive = (work / "level6-positive.events").read_bytes().splitlines()
        if positive[PREDECESSOR:-1] != records:
            raise ValueError("fresh replay suffix differs")
        level5.check(work, image, "positive", positive, env, start)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("generate", "audit", "inventory", "checkpoint", "replay", "controls"):
        command = commands.add_parser(name)
        command.add_argument("milawa", type=Path, help="local generated Milawa tree")
        command.add_argument("work", type=Path, help="empty external scratch directory")
        command.add_argument("--context", type=Path, required=True, help="local pinned Level 4 context")
        if name == "generate":
            command.add_argument("--jobs", type=int, default=4)
        if name in ("checkpoint", "replay"):
            command.add_argument("--checked-level3", type=Path, help="trusted local pinned Level 3 handoff")
        if name == "replay":
            command.add_argument("--literal", action="store_true")
        if name == "controls":
            command.add_argument("--trusted-local-level5", type=Path, required=True,
                                 help="local checkpoint output from this tool's checked replay")
    args = parser.parse_args()
    try:
        milawa = args.milawa.resolve()
        if milawa.is_relative_to(HERE.parents[1]):
            raise ValueError("choose a pinned ACL2 checkout outside the repository")
        work, context = first.workspace(args.work), args.context.resolve()
        env = first.runtime_environment()
        if args.command == "generate":
            generate(milawa, work, context, args.jobs, env)
        elif args.command == "checkpoint":
            checkpoint(milawa, work, context, args.checked_level3, env)
        else:
            records = audit(milawa, work, context)
            if args.command == "inventory":
                inventory(milawa, work, env)
            elif args.command == "replay":
                if args.checked_level3 and not args.literal:
                    parser.error("use controls for the linked positive; replay uses a fresh seed")
                replay(milawa, work, records, args.checked_level3, args.literal, env)
            elif args.command == "controls":
                controls(work, records, args.trusted_local_level5.resolve(), env)
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as exc:
        parser.exit(1, f"{exc}\n")


if __name__ == "__main__":
    main()
