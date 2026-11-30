#!/usr/bin/env python3
"""Generate, audit, inventory and continuously replay the pinned Level 8 export."""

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
import level7


HERE = Path(__file__).resolve().parent
INDEX = "Proofs/level8.events"
IMAGE = "acl2-images/level8-symmetry"
PREDECESSOR = 9390
FIDELITY = level7.FIDELITY.replace(b"level7", b"level8").replace(b"LEVEL7", b"LEVEL8")
SWITCH = b"(SWITCH LEVEL8.PROOFP)"
TARGET = re.compile(r"^(bootstrap/level8/[^\s]+\.mpcert) : \$\(([^)]+)\)$", re.M)


def pins():
    return json.loads((HERE / "level8.json").read_text())


def source_plan(milawa):
    reference = HERE / "level8-sources.tsv"
    first.expect_digest(reference, pins()["source_manifest_sha256"])
    for row in reference.read_text(encoding="ascii").splitlines():
        digest, name = row.split("\t")
        path = milawa / name
        if path.resolve() != path:
            raise ValueError(f"refuse redirected source {name}")
        first.expect_digest(path, digest)
    acl2 = milawa / "ACL2"
    deps = (acl2 / "Makefile-pdeps").read_text(encoding="ascii")
    assignments = dict(line.split(" := ", 1) for line in deps.replace("\\\n", " ").splitlines()
                       if " := " in line)
    rules = TARGET.findall(deps)
    if len(rules) != 35 or len({target for target, _ in rules}) != 35:
        raise ValueError("expected 35 distinct Level 8 provisional targets")
    image_deps = ["acl2-images/level7-symmetry",
                  *assignments["PCDEPS_FOR_bootstrap__level7__level7"].split()]
    rows = [[IMAGE, *image_deps], *([target, *assignments[key].split()] for target, key in rules)]
    plan = "".join("\t".join([target, *sorted(prerequisites)]) + "\n"
                   for target, *prerequisites in rows).encode("ascii")
    reference = HERE / "level8-dependencies.tsv"
    first.expect_digest(reference, pins()["dependency_manifest_sha256"])
    if reference.read_bytes() != plan:
        raise ValueError("upstream Level 8 make graph differs from pinned prerequisites")
    level7.check_terminal_inventory(acl2, deps)
    return [target for target, _ in rules]


def generate(milawa, work, context, jobs, env):
    if any(char.isspace() for char in str(milawa)) or jobs < 1:
        raise ValueError("expected a whitespace-free checkout path and positive job count")
    prior = work / "predecessor"
    prior.mkdir()
    level7.audit(milawa, prior, context)
    targets = source_plan(milawa)
    proof_dir = milawa / "Proofs/level8"
    if proof_dir.resolve() != proof_dir:
        raise ValueError(f"refuse redirected output directory {proof_dir}")
    proof_dir.mkdir(exist_ok=True)
    acl2 = milawa / "ACL2"
    options = ["make", "SHELL=/bin/bash", f"ACL2={milawa.parents[2] / 'saved_acl2'}"]
    build_env = {**env, "SBCL_USER_ARGS": "--dynamic-space-size 8192 --control-stack-size 512"}
    first.run(options + ["-j1", IMAGE], acl2, work / "image.log", build_env)
    first.run(options + [f"-j{jobs}", *targets], acl2, work / "generate.log", build_env)
    return audit(milawa, work, context)


def record_export(milawa, work):
    index = milawa / INDEX
    if index.resolve() != index:
        raise ValueError(f"refuse redirected source index {index}")
    records = list(filter(None, index.read_bytes().splitlines()))
    if (len(records) < 3 or records.pop() != b'(FINISH "level8")'
            or records[-2:] != [FIDELITY, SWITCH]
            or any(not row.startswith((b"(DEFINE ", b"(VERIFY ")) for row in records[:-1])):
        raise ValueError("unexpected literal Level 8 commands or fidelity tail")
    manifest = level6.export_manifest(milawa, work, records, stage=8, predecessor=PREDECESSOR)
    duplicates = work / "level8-duplicate-paths.tsv"
    if duplicates.read_bytes() != b"proof\tevents\n":
        raise ValueError(f"repeated literal Level 8 proof paths, see {duplicates}")
    return records, manifest


def stage_export(milawa, work, records, manifest):
    suffix = level4.event_bytes(records)
    streams = {
        "level8-stage.events": suffix,
        "through-level8-literal.events": (work / "through-level7-literal.events").read_bytes() + suffix,
        "through-level8.events": (work / "through-level7.events").read_bytes() + suffix,
    }
    literal = streams["through-level8-literal.events"].splitlines()
    repaired = streams["through-level8.events"].splitlines()
    repairs = tuple(row[0] for row in level4.PINS["repairs"])
    if (len(repaired) != PREDECESSOR + len(records) or len(literal) != len(repaired)
            or tuple(i for i, (a, b) in enumerate(zip(literal, repaired), 1) if a != b) != repairs):
        raise ValueError("expected the ordered original export with exactly the two Level 4 repairs")
    cumulative = work / "manifest.tsv"
    rows = cumulative.read_bytes().splitlines() + manifest.splitlines()
    cumulative.write_bytes(level4.event_bytes(sorted(rows, key=lambda row: row.split(b"\t")[2])))
    (work / "Proofs/level8").symlink_to(milawa / "Proofs/level8", target_is_directory=True)
    for name, data in streams.items():
        (work / name).write_bytes(data)
    return streams


def audit(milawa, work, context):
    source_plan(milawa)
    level7.audit(milawa, work, context)
    records, manifest = record_export(milawa, work)
    streams = stage_export(milawa, work, records, manifest)
    expected = pins()
    first.expect_digest(milawa / INDEX, expected["raw_index_sha256"])
    counts = Counter(level5.COMMAND.match(record)[1].decode("ascii") for record in records)
    if counts != expected["event_counts"]:
        raise ValueError(f"unexpected Level 8 event inventory {counts}")
    reference = HERE / "level8-reference.tsv"
    first.expect_digest(reference, expected["manifest_sha256"])
    if reference.read_bytes() != manifest:
        raise ValueError("regenerated Level 8 proof manifest differs")
    for name, digest in expected["audit_files"].items():
        first.expect_digest(work / name, digest)
    first.expect_digest(HERE / "level8-event-order.tsv", expected["audit_files"]["level8-event-order.tsv"])
    first.expect_digest(work / "manifest.tsv", expected["cumulative_manifest_sha256"])
    for name in streams:
        first.expect_digest(work / name, expected["streams"][name])
    print(f"Verified {len(records)} Level 8 events and {len(manifest.splitlines())} source files", flush=True)
    return records


def split_variant(lift, lift_limit, split_limit, children, width, scalar, truth,
                  top_if, neg_if, nested_if, double_neg):
    shape = "+".join(name for name, count in (
        ("top-if", top_if), ("negated-top-if", neg_if), ("argument-if", nested_if),
        ("double-negation", double_neg)) if count)
    if not shape:
        shape = "scalar" if scalar == width else "structured"
    residual = "none" if children == 0 else "one" if children == 1 else "multiple"
    covered = not lift and not split_limit and scalar == width and truth > 0 and children == 0
    return (lift, lift_limit, split_limit, shape, residual, "yes" if covered else "no")


def inventory(milawa, work, records, env):
    prefix = (work / "through-level7.events").read_bytes().splitlines()
    shape = work / "negative-predicates.events"
    shape.write_bytes(level4.event_bytes([prefix[5681], prefix[5686]]))
    log = work / "inventory.log"
    first.run([first.SBCL, "--dynamic-space-size", "8192", "--control-stack-size", "512",
               "--script", str(HERE / "level8-inventory.lisp"), str(milawa / "milawa.lsp"),
               str(work / "level8-stage.events"), str(PREDECESSOR + 1), str(shape)], work, log, env)
    rows = {}
    clusters = defaultdict(list)
    methods = defaultdict(list)
    total_nodes = Counter()
    counts = Counter()
    uses = ["event\tpreorder_node\tlift\tliftlimit\tsplitlimit\tchild_proofs\tliterals\t"
            "scalar_literals\ttrue_quotes\ttop_if\tnegated_top_if\targument_if\tdouble_negation\n"]
    for line in log.read_text(encoding="ascii").splitlines():
        if line.startswith("GRAPH\t"):
            _, event, roots, nodes, edges, splits, path = line.split("\t")
            rows[int(event)] = (int(roots), int(nodes), int(edges), int(splits), path)
        elif line.startswith("SPLIT\t"):
            event, ordinal, *payload = map(int, line.split("\t")[1:])
            clusters[split_variant(*payload)].append((event, ordinal, *payload[3:5]))
            counts[event] += 1
            uses.append(line.removeprefix("SPLIT\t") + "\n")
        elif line.startswith("METHOD\t"):
            _, event, method, count, ordinal = line.split("\t")
            methods[method].append((int(event), int(count), int(ordinal)))
            total_nodes[int(event)] += int(count)
    if list(rows) != list(range(PREDECESSOR + 1, PREDECESSOR + len(records))) or not counts:
        raise ValueError("incomplete Level 8 inventory")
    if any(total_nodes[n] != row[1] or counts[n] != row[3] for n, row in rows.items()):
        raise ValueError("inconsistent appeal counts")
    manifest = {path: (int(size), digest) for digest, size, path in (
        line.split("\t") for line in (work / "level8-manifest.tsv").read_text().splitlines())}
    graphs = ["event\troots\tnodes\tedges\tsplit_nodes\tbytes\tproof_sha256\tproof\n"]
    for event, (roots, nodes, edges, splits, path) in rows.items():
        size, digest = manifest[path]
        graphs.append(f"{event}\t{roots}\t{nodes}\t{edges}\t{splits}\t{size}\t{digest}\t{path}\n")
    variants = ["lift\tliftlimit\tsplitlimit\tshape\tresidual\tmatches_6604_shape\tfiles\tnodes\tfirst_event\t"
                "first_preorder_node\tmax_children\tmax_literals\tfirst_proof_sha256\tfirst_proof\n"]
    for variant, hits in sorted(clusters.items(), key=lambda pair: pair[1][0][:2]):
        event, ordinal, _, _ = hits[0]
        path = rows[event][-1]
        data = (*variant, len({hit[0] for hit in hits}), len(hits), event, ordinal,
                max(hit[2] for hit in hits), max(hit[3] for hit in hits), manifest[path][1], path)
        variants.append("\t".join(map(str, data)) + "\n")
    summary = ["method\tfiles\tnodes\tfirst_event\tfirst_preorder_node\tfirst_proof\n"]
    for method, hits in sorted(methods.items()):
        event, _, ordinal = hits[0]
        data = (method, len(hits), sum(hit[1] for hit in hits), event, ordinal, rows[event][-1])
        summary.append("\t".join(map(str, data)) + "\n")
    for name, data in (("level8-graphs.tsv", graphs), ("level8-splits.tsv", uses), ("level8-methods.tsv", summary),
                       ("level8-variants.tsv", variants)):
        (work / name).write_text("".join(data), encoding="ascii")
    print(f"Inspected {len(rows)} original proof files and {counts.total()} Level 7 split nodes", flush=True)


def replay(milawa, work, checked_level3, env):
    if checked_level3:
        image, start = level6.stage_level3(work, checked_level3)
        first.expect_digest(work / f"{image}.sbcl", level6.LEVEL3_CORE)
    else:
        first.build_kernel(milawa, work, env)
        image, start = "base", 1
    stream = work / "through-level8.events"
    first.expect_digest(stream, pins()["streams"][stream.name])
    records = stream.read_bytes().splitlines()[start - 1:]
    label = "level8-positive"
    print(f"Checking {len(records)} continuous commands from {start} under the {image} core", flush=True)
    level5.check(work, image, label, records, env, start)
    receipt = {
        "start": start,
        "through": start - 1 + len(records),
        "ordered_commands": len(records),
        "core_sha256": first.sha256(work / f"{image}.sbcl"),
        "full_stream_sha256": first.sha256(stream),
        "sent_stream_sha256": sha256(level4.event_bytes(records)).hexdigest(),
        "trace_sha256": first.sha256(work / f"{label}.log"),
        "checker_exit": 0,
        "verdict": first.COMPLETE,
    }
    (work / f"{label}-verified.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"Verified continuous Level 8 replay from {start} through {receipt['through']} and EOF", flush=True)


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
            records = audit(milawa, work, context)
            if args.command == "inventory":
                inventory(milawa, work, records, env)
                for name, digest in pins()["inventory"].items():
                    first.expect_digest(work / name, digest)
                first.expect_digest(HERE / "level8-variants.tsv", pins()["inventory"]["level8-variants.tsv"])
            elif args.command == "replay":
                replay(milawa, work, args.checked_level3.resolve() if args.checked_level3 else None, env)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"milawa level8: {error}\n")


if __name__ == "__main__":
    main()
