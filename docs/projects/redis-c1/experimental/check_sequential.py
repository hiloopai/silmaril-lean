#!/usr/bin/env python3
"""Validate the experimental Redis C1 queue and optionally replay its pinned probes."""

import argparse
from collections import Counter
import json
from pathlib import Path
import shlex
import subprocess
import tomllib


HERE = Path(__file__).resolve().parent

SERVER = r"""
set -eu
dir=$(mktemp -d)
cd "$dir"
sock="$dir/redis.sock"
redis-server --port 0 --unixsocket "$sock" --save "" --appendonly no "$@" >server.log 2>&1 &
pid=$!
trap 'kill "$pid" 2>/dev/null || true; wait "$pid" || true' EXIT
cli() { redis-cli -s "$sock" -3 --json "$@"; }
for retry in $(seq 100); do
    if [ -S "$sock" ] && cli PING 2>/dev/null | grep -qx '"PONG"'; then
        cli HELLO 3
        break
    fi
    if ! kill -0 "$pid" 2>/dev/null; then break; fi
    sleep 0.1
done
if [ ! -S "$sock" ]; then cat server.log >&2; exit 1; fi
connection() { printf '%s\n' "$@" | cli; }
"""


def require(condition, message):
    if not condition:
        raise ValueError(message)


def identifiers(records, kind):
    ids = [record["id"] for record in records]
    require(len(set(ids)) == len(ids), f"duplicate {kind} ID")


def select(selectors, inventory):
    included, excluded = set(), set()
    for spec in selectors:
        selector = spec.removeprefix("!")
        if selector.startswith("@"):
            matches = {n for n, row in inventory.items() if row["family"] == selector[1:]}
        elif selector.endswith("|*"):
            root = selector[:-2]
            matches = {n for n in inventory if n == root or n.startswith(root + "|")}
        else:
            matches = {selector} & inventory.keys()
        require(matches, f"selector matched no inventory row: {spec}")
        (excluded if spec.startswith("!") else included).update(matches)
    require(excluded <= included, f"exclusions outside selection: {sorted(excluded - included)}")
    require(included - excluded, f"empty selection: {selectors}")
    return included - excluded


def tracked_paths(checkout, commit):
    return set(subprocess.check_output(
        ["git", "-C", checkout, "ls-tree", "-rz", "--full-tree", "--name-only", commit],
        text=True,
    ).split("\0"))


def validate(queue, inventory, reference, coverage, probes, args):
    require(queue["schema"] == inventory["schema"] == coverage["schema"] == probes["schema"] == 1,
            "unsupported schema")
    require(queue["release"] == inventory["release"] == reference["release"]
            and inventory["server_commit"] == reference["server"]["commit"]
            and inventory["runtime_image"] == reference["runtime"]["image"],
            "queue, inventory and reference name different pins")
    require(queue["scope"] == "standalone-core" and probes["profile"] == "standalone-bundled"
            and probes["protocol"] == 3, "unsupported discovery or probe profile")
    require(queue["status"] == "experimental" and queue["implementation_status"] == "planned"
            and queue["audit_status"] == "targeted" and probes["status"] == "targeted-observations",
            "this checker validates planning and observations")
    rows = {row["name"]: row for row in inventory["commands"]}
    require(len(rows) == len(inventory["commands"]), "duplicate inventory name")
    scope = {name for name, row in rows.items() if queue["scope"] in row["profiles"]}

    batches = queue["batch"]
    boundaries = queue["boundary"]
    cases = probes["cases"]
    for kind, records in (("batch", batches), ("boundary", boundaries),
                          ("choice", queue["choice"]), ("case", cases)):
        identifiers(records, kind)

    server_paths = set()
    doc_paths = set()
    for record in batches + boundaries + cases:
        require(record.get("server") or record.get("module_source"),
                f'{record["id"]}: missing upstream source')
        server_paths.update(record.get("server", []))
        doc_paths.update(record.get("docs", []))
        for locator in record.get("module_source", []):
            module, _, path = locator.partition(":")
            require(path and module in reference["bundled_modules"],
                    f'{record["id"]}: invalid module source: {locator}')

    for checkout, commit, paths in (
        (args.redis_source, reference["server"]["commit"], server_paths),
        (args.redis_docs, reference["documentation"]["commit"], doc_paths),
    ):
        if checkout:
            missing = paths - tracked_paths(checkout, commit)
            require(not missing, f"missing pinned source paths in {checkout}: {sorted(missing)}")

    for section in batches + boundaries:
        missing = set(section["requires"]) - queue["interfaces"].keys()
        require(not missing, f'{section["id"]}: unknown interfaces {sorted(missing)}')

    assigned = set()
    summary = {}
    for batch in batches:
        name = batch["id"]
        require(batch["area"] in coverage["area"], f"{name}: unknown reference area")
        require(batch["stage"] in {"reserved", "data", "extension"}, f"{name}: unknown stage")
        missing = set(batch.get("after", [])) - summary.keys()
        require(not missing, f"{name}: predecessors must appear earlier: {sorted(missing)}")
        entries = select(batch["selectors"], rows)
        outside = {n for n in entries - scope if rows[n]["profiles"]}
        require(not outside, f"{name}: rows outside standalone core: {sorted(outside)}")
        overlap = assigned & entries
        require(not overlap, f"{name}: duplicate allocation: {sorted(overlap)}")
        assigned.update(entries)
        summary[name] = counts(entries, scope)
    for boundary in boundaries:
        select(boundary["selectors"], rows)

    probe_scope = {n for n, row in rows.items() if probes["profile"] in row["profiles"]
                   or not row["profiles"]}
    for name, check in probes["registry_flags"].items():
        require(name in probe_scope and rows[name]["profiles"],
                f"flag check requires a visible row: {name}")
        flags = set(rows[name].get("flags", []))
        require(set(check.get("present", [])) <= flags and not set(check.get("absent", [])) & flags,
                f"{name}: registry flags differ from the audit")
    for case in cases:
        require(case["rows"] and set(case["rows"]) <= probe_scope,
                f'{case["id"]}: unknown row for probe profile')
        require(case["connections"] and all(case["connections"]),
                f'{case["id"]}: expected nonempty connections')
        for connection in case["connections"]:
            for step in connection:
                argv = step["argv"]
                expected = step["expected"]
                require(argv and all(isinstance(arg, str) and arg.isascii()
                                     and arg.isprintable() for arg in argv),
                        f'{case["id"]}: probes use printable ASCII argv')
                require(argv[0].lower() in probe_scope, f'{case["id"]}: unknown command {argv[0]}')
                require(set(expected) in ({"reply"}, {"error_prefix"}),
                        f'{case["id"]}: expected reply or error prefix')
                if "error_prefix" in expected:
                    prefix = expected["error_prefix"]
                    require(isinstance(prefix, str) and prefix, f'{case["id"]}: empty error prefix')
    return {
        "profile": queue["scope"],
        "total": counts(assigned, scope),
        "unqueued_visible_entries": len(scope - assigned),
        "batches": summary,
        "families": dict(sorted(Counter(rows[name]["family"] for name in assigned & scope).items())),
        "form_boundaries": len(boundaries),
    }


def counts(entries, scope):
    visible = entries & scope
    return {
        "roots": sum("|" not in name for name in visible),
        "entries": len(visible),
        "source_only": len(entries - scope),
    }


def replay(probes, reference):
    groups = []
    steps = []
    for case in probes["cases"]:
        for connection in case["connections"]:
            # redis-cli's stdin parser accepts double-quoted printable ASCII
            # arguments. JSON quoting preserves spaces, quotes and backslashes.
            lines = [" ".join(json.dumps(arg) for arg in step["argv"]) for step in connection]
            groups.append(shlex.join(["connection", *lines]))
            steps.extend((case["id"], step) for step in connection)
    runtime = reference["runtime"]
    modules = [reference["vector-sets"], *reference["bundled_modules"].values()]
    load = [arg for module in modules if "binary" in module
            for arg in ("--loadmodule", "/usr/local/lib/redis/modules/" + module["binary"])]
    response = subprocess.check_output([
        "docker", "run", "--rm", "-i", "--network", "host", "--platform", runtime["platform"],
        "--user", "redis", "--entrypoint", "sh", runtime["image"], "-s", "--", *load,
    ], input=SERVER + "\n".join(groups) + "\n", text=True, timeout=120)
    lines = response.splitlines()
    require(len(lines) == len(steps) + 1,
            f"expected HELLO and {len(steps)} command replies, got {len(lines)} lines")
    hello = json.loads(lines[0])
    require((hello["version"], hello["mode"], hello["proto"]) ==
            (reference["release"], "standalone", probes["protocol"]), "unexpected server profile")
    require({m["name"]: m["ver"] for m in hello["modules"]} ==
            {m["runtime_name"]: m["runtime_version"] for m in modules}, "unexpected loaded modules")
    for (case, step), line in zip(steps, lines[1:]):
        expected = step["expected"]
        prefix, separator, message = line.partition(":")
        is_error = prefix == "error" and separator == ":"
        if "error_prefix" in expected:
            matches = is_error and json.loads(message).startswith(expected["error_prefix"])
        else:
            matches = not is_error and json.dumps(json.loads(line), sort_keys=True) == json.dumps(
                expected["reply"], sort_keys=True)
        require(matches, f'{case}: {step["argv"]!r} expected {expected!r}, got {line}')
    print(f'Pinned {reference["release"]} probe replay passed '
          f'({len(probes["cases"])} cases, {len(steps)} replies)')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--redis-source", help="Git checkout containing the pinned server commit")
    parser.add_argument("--redis-docs", help="Git checkout containing the pinned documentation commit")
    parser.add_argument("--probe", action="store_true", help="replay the cases in the pinned Docker image")
    parser.add_argument("--counts", action="store_true", help="emit machine-readable queue counts")
    args = parser.parse_args()
    if args.counts and args.probe:
        parser.error("--counts and --probe are separate checks")
    queue = tomllib.loads((HERE / "sequential-queue.toml").read_text())
    inventory = json.loads((HERE / queue["inventory"]).read_text())
    reference = json.loads((HERE / queue["reference"]).read_text())
    coverage = tomllib.loads((HERE / queue["coverage"]).read_text())
    probes = json.loads((HERE / queue["probes"]).read_text())
    try:
        summary = validate(queue, inventory, reference, coverage, probes, args)
        if args.counts:
            print(json.dumps(summary, indent=2))
        else:
            totals = summary["total"]
            print(f'Queue validated ({len(summary["batches"])} batches, '
                  f'{totals["roots"]} roots, {totals["entries"]} visible entries, '
                  f'{totals["source_only"]} source-only entries, {summary["form_boundaries"]} boundaries)')
        if args.probe:
            replay(probes, reference)
    except (ValueError, subprocess.SubprocessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
