#!/usr/bin/env python3
"""Check the clock-free hash forms against the pinned standalone-core image."""

import argparse
from collections import Counter
from contextlib import contextmanager
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import tomllib

from check import C1, ROOT, TEST, Client, connect


def check_bindings(cases, reference, redis_source, redis_docs):
    bindings = tomllib.loads((C1 / "data-bindings-hash.toml").read_text())
    inventory = json.loads((C1 / bindings["inventory"]).read_text())
    rows = {row["name"]: row for row in inventory["commands"] if row["family"] == "hash"}
    profile = bindings["profile"]
    assert profile["release"] == inventory["release"] == reference["release"]
    assert inventory["server_commit"] == reference["server"]["commit"]
    source = (ROOT / bindings["model"]["defs"]).read_text().splitlines()
    forms = bindings["forms"]
    observed = [
        (bytes(case["argv"][0]).decode().lower(), len(case["argv"]))
        for case in cases if case["hashForm"]
    ]
    selected = set()
    for name, arity in observed:
        matching = [i for i, form in enumerate(forms) if form["inventory_entry"] == name
                    and form.get("argc", arity) == arity]
        assert len(matching) == 1, (name, arity, matching)
        selected.add(matching[0])
    assert selected == set(range(len(forms)))
    covered = {form["inventory_entry"] for form in forms}
    deferred = {name for row in bindings["deferred"] for name in row["inventory_entries"]}
    assert covered.isdisjoint(deferred) and covered | deferred == rows.keys()
    for form in forms:
        row = rows[form["inventory_entry"]]
        assert profile["inventory_profile"] in row["profiles"]
        assert row["source"] in form["redis_source"]
        assert form["form"].split()[0].lower() == form["inventory_entry"]
        assert form["coverage"] in {"full", "relational"}
        assert any(line.startswith(f'  | {form["constructor"]} (') for line in source)
    for checkout, pin, paths in (
        (redis_source, reference["server"]["commit"],
         {path for form in forms for path in form["redis_source"]}),
        (redis_docs, reference["documentation"]["commit"], {form["docs"] for form in forms}),
    ):
        if checkout:
            for path in sorted(paths):
                subprocess.run(["git", "-C", checkout, "cat-file", "-e", f"{pin}:{path}"], check=True)
    return len(forms)


def bulk_array(reply):
    assert isinstance(reply, list), reply
    return [bytes(item["bulk"]) for item in reply]


def pairs(items):
    assert len(items) % 2 == 0, items
    return list(zip(items[::2], items[1::2]))


def matches_spec(actual, spec):
    if "exact" in spec:
        return actual == spec["exact"]
    if "randomField" in spec:
        return actual in [{"bulk": field} for field, _ in spec["randomField"]]
    entries = [(bytes(field), bytes(value))
               for field, value in spec.get("permutation", spec.get("sample"))]
    actual = bulk_array(actual)
    match spec["view"]:
        case "fields":
            eligible = [field for field, _ in entries]
        case "values":
            eligible = [value for _, value in entries]
        case "pairs":
            actual = pairs(actual)
            eligible = entries
    if "permutation" in spec:
        return Counter(actual) == Counter(eligible)
    return (len(actual) == spec["count"] and all(item in eligible for item in actual)
            and (spec["replacement"] or len(set(actual)) == len(actual)))


def check_model(cases, path, reference, expected_encodings, client_type=Client):
    seen_encodings = set()
    with connect(path) as connection:
        client = client_type(connection)
        info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
        assert f"redis_version:{reference['release']}".encode() in info
        assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
        for index, case in enumerate(cases, 1):
            argv = [bytes(arg) for arg in case["argv"]]
            actual = client.request(*argv)
            assert matches_spec(actual, case["reply"]), (index, argv, actual, case["reply"])
            count = client.request(b"DBSIZE")
            assert count == sum(item["value"] is not None for item in case["store"]), (index, argv, count)
            for item in case["store"]:
                key, expected = bytes(item["key"]), item["value"]
                if expected is not None and "hash" in expected:
                    assert client.request(b"TYPE", key) == "hash", (index, argv, key)
                    seen_encodings.add(bytes(client.request(b"OBJECT", b"ENCODING", key)["bulk"]))
                    actual = pairs(bulk_array(client.request(b"HGETALL", key)))
                    wanted = [(bytes(field), bytes(value)) for field, value in expected["hash"]]
                    assert Counter(actual) == Counter(wanted), (index, argv, key, actual, wanted)
                else:
                    actual = client.lookup(key)
                    assert actual == expected, (index, argv, key, actual, expected)
    assert seen_encodings == expected_encodings, seen_encodings


@contextmanager
def running_redis(reference, config):
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-hash-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host",
            "--platform", runtime["platform"], "--entrypoint", "redis-server",
            "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no", *config,
        ], text=True).strip()
        try:
            yield Path(directory) / "redis.sock"
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)


def lean_cases():
    result = subprocess.run(
        [os.environ.get("LAKE", "lake"), "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
         "--run", TEST / "HashDifferential.lean"],
        stdout=subprocess.PIPE, text=True, cwd=ROOT,
    )
    if result.returncode:
        raise SystemExit(result.stdout or result.returncode)
    return [json.loads(line) for line in result.stdout.splitlines()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--redis-source", type=Path, help="Git checkout containing the pinned commit")
    parser.add_argument("--redis-docs", type=Path, help="Git checkout containing the pinned commit")
    args = parser.parse_args()
    reference = json.loads((C1 / "reference.json").read_text())
    cases = lean_cases()
    form_count = check_bindings(cases, reference, args.redis_source, args.redis_docs)
    profiles = [
        ("listpack", (), {b"listpack"}),
        ("hashtable", ("--hash-max-listpack-entries", "0"), {b"hashtable"}),
        ("template", ("--hash-min-template-entries", "2", "--hash-max-template-entries", "128"),
         {b"listpack", b"template-listpack"}),
    ]
    for profile, config, encodings in profiles:
        with running_redis(reference, config) as path:
            check_model(cases, path, reference, encodings)
        print(f"Redis {reference['release']} {profile}: matched {len(cases)} replies and logical stores")
    print(f"Checked {form_count} hash form bindings against the pinned inventory")


if __name__ == "__main__":
    main()
