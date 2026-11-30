#!/usr/bin/env python3
"""Reconcile pinned Redis source registrations with its live discovery API."""

import argparse
from collections import Counter
import difflib
import io
import json
from pathlib import Path
import re
import socket
import subprocess
import tarfile
import tomllib


HERE = Path(__file__).resolve().parent
PROFILES = {
    "standalone-core": ("standalone", False),
    "standalone-bundled": ("standalone", True),
    "cluster-core": ("cluster", False),
    "cluster-bundled": ("cluster", True),
    "sentinel": ("sentinel", False),
}

# Only the cluster bus needs TCP. The probe config binds it to loopback and
# leaves the Redis client port disabled in every profile.
PROBE = r"""
set -eu
mode=$1
bus_port=$2
shift 2
dir=$(mktemp -d)
cd "$dir"
sock="$dir/redis.sock"
if [ "$mode" = sentinel ]; then
    printf 'port 0\nunixsocket %s\n' "$sock" > sentinel.conf
    set -- sentinel.conf --sentinel
else
    set -- --port 0 --unixsocket "$sock" --save "" --appendonly no "$@"
fi
if [ "$mode" = cluster ]; then
    set -- "$@" --bind 127.0.0.1 --cluster-enabled yes --cluster-port "$bus_port" \
        --cluster-bus-port-protected-mode no
fi
redis-server "$@" > server.log 2>&1 &
pid=$!
trap 'kill "$pid" 2>/dev/null || true; wait "$pid" || true' EXIT
for retry in $(seq 100); do
    if [ -S "$sock" ] && redis-cli -s "$sock" PING 2>/dev/null | grep -qx PONG; then
        redis-cli -s "$sock" -3 -e --json HELLO 3
        redis-cli -s "$sock" -3 -e --json COMMAND COUNT
        redis-cli -s "$sock" -3 -e --json COMMAND INFO
        redis-cli -s "$sock" -3 -e --json COMMAND DOCS
        exit 0
    fi
    if ! kill -0 "$pid" 2>/dev/null; then break; fi
    sleep 0.1
done
cat server.log >&2
exit 1
"""


def read_source(source, reference):
    commit = reference["server"]["commit"]
    vector_path = reference["vector-sets"]["registration_source"]
    head = subprocess.check_output(
        ["git", "-C", source, "rev-parse", "HEAD"], text=True
    ).strip()
    if head != commit:
        raise ValueError(f"Redis checkout is {head}, expected {commit}")
    archive = subprocess.check_output(
        ["git", "-C", source, "archive", commit, "src/commands",
         "modules/modules.yaml", vector_path]
    )
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        files = {
            member.name: tar.extractfile(member).read().decode()
            for member in tar if member.isfile()
        }

    manifest = files["modules/modules.yaml"]
    modules = {
        name: (repo, tag) for name, repo, tag in re.findall(
            r"^  - name: (\S+)\n    repo: (\S+)\n    ref: (\S+)$", manifest, re.M
        )
    }
    expected = {
        name: (module["repository"], module["tag"])
        for name, module in reference["bundled_modules"].items()
    }
    if modules != expected:
        raise ValueError("bundled module references do not match modules/modules.yaml")

    commands = {}
    for path, content in files.items():
        if not path.endswith(".json"):
            continue
        for entry, definition in json.loads(content).items():
            name = entry.lower()
            if "container" in definition:
                name = definition["container"].lower() + "|" + name
            if name in commands:
                raise ValueError(f"duplicate source command {name}")
            commands[name] = (path, definition)

    vectors = {
        name.lower() for name in re.findall(
            r'RedisModule_CreateCommand\(ctx,\s*"([^"]+)"', files[vector_path]
        )
    }
    if not vectors:
        raise ValueError(f"no vector-set registrations in {vector_path}")
    return commands, vectors


def command_info(entries):
    """Flatten each parent and its registered subcommands from COMMAND INFO."""
    for entry in entries:
        name, arity, flags, first, last, step, acl, tips, keys, children = entry
        record = {"arity": arity}
        if name != name.lower():
            record["reported_name"] = name
        for field, values in (("flags", flags), ("acl", acl), ("tips", tips)):
            if values:
                record[field] = sorted(values)
        if (first, last, step) != (0, 0, 0):
            record["legacy_keys"] = [first, last, step]
        if keys:
            record["key_specs"] = [
                {**spec, "flags": sorted(spec["flags"])} for spec in keys
            ]
        if children:
            record["has_subcommands"] = True
        yield name.lower(), record
        yield from command_info(children)


def command_docs(entries):
    for name, entry in entries.items():
        yield name.lower(), entry
        yield from command_docs(entry.get("subcommands") or {})


def capture(reference, profile):
    mode, bundled = PROFILES[profile]
    vector = reference["vector-sets"]
    modules = {} if mode == "sentinel" else {"vector-sets": vector}
    load = []
    if bundled:
        for name, module in reference["bundled_modules"].items():
            modules[name] = module
            load += ["--loadmodule", "/usr/local/lib/redis/modules/" + module["binary"]]
    bus_port = 0
    if mode == "cluster":
        with socket.socket() as listener:
            listener.bind(("127.0.0.1", 0))
            bus_port = listener.getsockname()[1]

    runtime = reference["runtime"]
    output = subprocess.check_output(
        ["docker", "run", "--rm", "--network", "host", "--platform",
         runtime["platform"], "--user", "redis", "--entrypoint", "sh", runtime["image"],
         "-c", PROBE, "inventory", mode, str(bus_port), *load],
        text=True, timeout=120,
    )
    hello, count, info, docs = map(json.loads, output.splitlines())
    expected_modules = {m["runtime_name"]: m["runtime_version"] for m in modules.values()}
    seen_modules = {m["name"]: m["ver"] for m in hello["modules"]}
    if (hello["version"], hello["mode"], hello["proto"], seen_modules) != (
        reference["release"], mode, 3, expected_modules
    ):
        raise ValueError(f"{profile}: unexpected HELLO response {hello!r}")

    flat_info = list(command_info(info))
    flat_docs = list(command_docs(docs))
    records = dict(flat_info)
    documents = dict(flat_docs)
    if (len(info) != count or len(docs) != count
            or len(records) != len(flat_info) or len(documents) != len(flat_docs)
            or records.keys() != documents.keys()):
        raise ValueError(f"{profile}: inconsistent discovery replies")
    origins = {m["runtime_name"]: name for name, m in modules.items()}
    for name, entry in documents.items():
        record = records[name]
        origin = origins[entry["module"]] if "module" in entry else "core"
        group = entry["group"]
        family = group
        if origin == "vector-sets":
            family = origin
        elif origin in reference["bundled_modules"]:
            prefix, separator, _ = name.partition(".")
            family = prefix if separator else origin
        record.update(origin=origin, group=group, family=family)
        for field in ("since", "deprecated_since", "replaced_by", "doc_flags"):
            if field in entry:
                record[field] = entry[field]
        if entry.get("arguments"):
            record["has_documented_arguments"] = True
    return records


def check_registration(profile, records, source, vectors):
    mode, _ = PROFILES[profile]
    expected = set()
    for name, (_, entry) in source.items():
        flags = entry.get("command_flags", [])
        if {"INTERNAL", "EXPERIMENTAL"}.intersection(flags):
            continue
        if mode == "sentinel" and "SENTINEL" not in flags:
            continue
        if mode != "sentinel" and "ONLY_SENTINEL" in flags:
            continue
        expected.add(name)
    core = {name for name, record in records.items() if record["origin"] == "core"}
    if core != expected:
        raise ValueError(
            f"{profile}: core source/runtime mismatch, "
            f"source only {sorted(expected - core)}, runtime only {sorted(core - expected)}"
        )
    for name in core:
        _, entry = source[name]
        source_group = entry["group"].replace("_", "-")
        if entry["arity"] != records[name]["arity"] or source_group != records[name]["group"]:
            raise ValueError(f"{profile}: inconsistent core arity/group for {name}")
    observed_vectors = {
        name for name, record in records.items() if record["origin"] == "vector-sets"
    }
    if observed_vectors != (set() if mode == "sentinel" else vectors):
        raise ValueError(f"{profile}: vector-set source/runtime mismatch")


def generate(reference, source, vectors):
    observations = {}
    counts = {}
    for profile in PROFILES:
        records = capture(reference, profile)
        check_registration(profile, records, source, vectors)
        counts[profile] = {
            "entries": len(records),
            "top_level": sum("|" not in name for name in records),
            "by_origin": dict(Counter(record["origin"] for record in records.values())),
        }
        for name, record in records.items():
            observations.setdefault(name, {})[profile] = record

    rows = []
    for name in sorted(source.keys() | observations.keys()):
        seen = observations.get(name, {})
        row = {"name": name, "profiles": list(seen)}
        if seen:
            first = next(iter(seen.values()))
            row.update(first)
            if any(record != first for record in seen.values()):
                raise ValueError(f"{name}: discovery metadata varies by profile")
        if name in source:
            path, declaration = source[name]
            row["source"] = path
            row["handler"] = declaration.get("function")
            if not seen:
                flags = declaration["command_flags"]
                if "EXPERIMENTAL" in flags:
                    visibility = "omitted-by-upstream-codegen"
                elif "INTERNAL" in flags:
                    visibility = "internal-client-only"
                else:
                    raise ValueError(f"{name}: unaccounted source command")
                row.update(
                    origin="core", group=declaration["group"], family=declaration["group"],
                    arity=declaration["arity"], source_flags=flags, visibility=visibility,
                )
        elif name in vectors:
            row["source"] = reference["vector-sets"]["registration_source"]
        rows.append(row)

    return {
        "schema": 1,
        "release": reference["release"],
        "server_commit": reference["server"]["commit"],
        "runtime_image": reference["runtime"]["image"],
        "counts": {
            "entries": len(rows),
            "source_only": sum(not row["profiles"] for row in rows),
            "by_family": dict(Counter(row["family"] for row in rows)),
            "by_profile": counts,
        },
        "commands": rows,
    }


def check_coverage(inventory, redis_source):
    with (HERE / "coverage.toml").open("rb") as file:
        coverage = tomllib.load(file)
    commands = {row["name"] for row in inventory["commands"]}
    families = Counter()
    source_paths = set()
    for name, area in coverage["area"].items():
        families.update(area.get("families", []))
        source_paths.update(area["server"])
        if str(area["batch"]) not in coverage["batches"]:
            raise ValueError(f"{name}: unknown implementation batch")
        unknown = set(area["examples"]) - commands
        if unknown:
            raise ValueError(f"{name}: unknown example commands {sorted(unknown)}")

    expected = dict.fromkeys(inventory["counts"]["by_family"], 1)
    if families != expected:
        raise ValueError("coverage.toml must assign each inventory family once")
    tracked = subprocess.check_output(
        ["git", "-C", redis_source, "ls-tree", "-rtz", "--full-tree", "--name-only",
         inventory["server_commit"]], text=True
    ).split("\0")
    missing = source_paths - set(tracked)
    if missing:
        raise ValueError(f"missing Redis source roots: {sorted(missing)}")


def render(inventory):
    # Use one line per registry entry so drift can be reviewed command by command.
    metadata = {key: value for key, value in inventory.items() if key != "commands"}
    header = json.dumps(metadata, indent=2, sort_keys=True, ensure_ascii=False)
    body = ",\n".join(
        "    " + json.dumps(row, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
        for row in inventory["commands"]
    )
    return header.removesuffix("\n}") + ',\n  "commands": [\n' + body + "\n  ]\n}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("redis_source", help="Git checkout of the Redis commit in reference.json")
    parser.add_argument("--check", action="store_true", help="compare with the checked-in inventory")
    args = parser.parse_args()
    reference = json.loads((HERE / "reference.json").read_text())
    source, vectors = read_source(args.redis_source, reference)
    inventory = generate(reference, source, vectors)
    check_coverage(inventory, args.redis_source)
    rendered = render(inventory)
    fixture = HERE / "inventory.json"
    if not args.check:
        fixture.write_text(rendered, encoding="utf-8")
        return
    expected = fixture.read_text(encoding="utf-8")
    if expected != rendered:
        print("".join(difflib.unified_diff(
            expected.splitlines(keepends=True), rendered.splitlines(keepends=True),
            fromfile="checked-in", tofile="regenerated"
        )), end="")
        raise SystemExit(1)
    print(f"{fixture.name} matches pinned source and runtime discovery")


if __name__ == "__main__":
    main()
