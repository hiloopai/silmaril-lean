#!/usr/bin/env python3
"""Replay the pinned Redis C1 replies as finite choices in the Lean set handler."""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import tomllib

from check import C1, ROOT, TEST, Client, connect


class SetClient(Client):
    def lookup(self, key):
        match self.request(b"TYPE", key):
            case "set":
                return {"set": sorted(item["bulk"] for item in self.request(b"SMEMBERS", key))}
            case "hash":
                items = [item["bulk"] for item in self.request(b"HGETALL", key)]
                return {"hash": sorted([field, value]
                                       for field, value in zip(items[::2], items[1::2], strict=True))}
            case _:
                return super().lookup(key)


def fixture(*args):
    result = subprocess.run([
        os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true", "--run",
        TEST / "SetsDifferential.lean", *args,
    ], stdout=subprocess.PIPE, text=True, cwd=ROOT)
    if result.returncode:
        raise SystemExit(result.stdout or result.returncode)
    return [json.loads(line) for line in result.stdout.splitlines()]


def form_id(name, argv):
    if name in {"srandmember", "spop"} and len(argv) == 3:
        return f"{name}.count"
    if name in {"sdiffcard", "sintercard", "sunioncard"} and len(argv) > 2 + int(argv[1]):
        return f"{name}.limit"
    return name


def check_bindings(requests, reference):
    bindings = tomllib.loads((C1 / "data-bindings-sets.toml").read_text())
    inventory = json.loads((C1 / "inventory.json").read_text())
    profile = bindings["profile"]
    assert profile["release"] == inventory["release"] == reference["release"]
    assert inventory["server_commit"] == reference["server"]["commit"]
    area = tomllib.loads((C1 / bindings["coverage_ledger"]).read_text())["area"]
    family = bindings["coverage"]["family"]
    assert family in area[bindings["coverage"]["area"]]["families"]
    rows = {r["name"]: r for r in inventory["commands"] if r["family"] == family}
    forms = bindings["forms"]
    modeled = {form["inventory_entry"] for form in forms}
    gaps = [name for gap in bindings["gaps"] for name in gap["inventory_entries"]]
    assert len(gaps) == len(set(gaps)) and not modeled.intersection(gaps)
    assert modeled.union(gaps) == rows.keys()
    ids = [form["id"] for form in forms]
    assert len(ids) == len(set(ids))
    sampled = set()
    for argv in requests:
        name = argv[0].decode().lower()
        if name in rows:
            sampled.add(form_id(name, argv))
            arity = rows[name]["arity"]
            assert len(argv) == arity if arity > 0 else len(argv) >= -arity
    assert sampled == set(ids), (sampled - set(ids), set(ids) - sampled)
    defs = (ROOT / bindings["model"]["defs"]).read_text().splitlines()
    for form in forms:
        row = rows[form["inventory_entry"]]
        assert profile["inventory_profile"] in row["profiles"]
        assert row["source"] in form["redis_source"]
        assert any(line.startswith(f'  | {form["constructor"]} (') for line in defs)
        assert form["coverage"] in {"full", "partial"}
        assert bool(form.get("excluded_forms")) == (form["coverage"] == "partial")
    return len(forms), len(modeled), len(gaps)


def choice_from(reply):
    if isinstance(reply, dict) and "bulk" in reply:
        return [reply["bulk"]]
    if isinstance(reply, list) and all(isinstance(item, dict) and "bulk" in item for item in reply):
        return [item["bulk"] for item in reply]
    return []


def collect(path, requests, keys, reference):
    with connect(path) as connection:
        client = SetClient(connection)
        info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
        assert f"redis_version:{reference['release']}".encode() in info
        assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
        vector = reference["vector-sets"]
        modules = client.request(b"MODULE", b"LIST")
        seen = {}
        for fields in modules:
            module = {bytes(key["bulk"]): value for key, value in zip(fields[::2], fields[1::2])}
            seen[bytes(module[b"name"]["bulk"]).decode("ascii")] = module[b"ver"]
        assert seen == {vector["runtime_name"]: vector["runtime_version"]}, seen
        observations = []
        for index, argv in enumerate(requests, 1):
            reply = client.request(*argv)
            store = [{"key": list(key), "value": client.lookup(key)} for key in keys]
            assert client.request(b"DBSIZE") == sum(item["value"] is not None for item in store), (
                index, argv, store,
            )
            observations.append({"reply": reply, "store": store})
    return observations


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    runtime = reference["runtime"]
    plan, = fixture()
    requests = [[bytes(arg) for arg in request] for request in plan["requests"]]
    keys = [bytes(key) for key in plan["keys"]]
    forms, commands, gaps = check_bindings(requests, reference)
    with TemporaryDirectory(prefix="redis-sets-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host",
            "--platform", runtime["platform"], "--entrypoint", "redis-server",
            "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            observations = collect(Path(directory) / "redis.sock", requests, keys, reference)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)
        samples = Path(directory) / "samples.json"
        samples.write_text(json.dumps([choice_from(event["reply"]) for event in observations]))
        modeled = fixture(samples)
    for index, (argv, actual, expected) in enumerate(zip(requests, observations, modeled, strict=True), 1):
        for item in expected["store"]:
            value = item["value"]
            if value is not None:
                for kind in ("set", "hash"):
                    if kind in value:
                        value[kind].sort()
        assert actual == expected, (index, argv, actual, expected)
    print(f"Redis {reference['release']}: matched reply and logical store after {len(requests)} steps")
    print(f"Pin-bound {forms} forms across {commands} set commands and accounted for {gaps} excluded selectors")


if __name__ == "__main__":
    main()
