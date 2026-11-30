#!/usr/bin/env python3
"""Compare the Lean data handlers with the Redis C1 pinned standalone-core image."""

import json
import os
from pathlib import Path
import socket
import subprocess
from tempfile import TemporaryDirectory
import time
import tomllib


ROOT = Path(__file__).resolve().parents[3]
C1 = ROOT / "docs/projects/redis-c1"
TEST = Path(__file__).resolve().parent


class Client:
    def __init__(self, connection):
        self.connection = connection
        self.input = connection.makefile("rb")

    def read_reply(self):
        line = self.input.readline()
        if not line.endswith(b"\r\n"):
            raise ValueError(f"incomplete Redis reply: {line!r}")
        kind, data = line[:1], line[1:-2]
        match kind:
            case b"+":
                return data.decode("ascii")
            case b"-":
                return {"error": data.decode("ascii")}
            case b":":
                return int(data)
            case b"$":
                size = int(data)
                if size == -1:
                    return None
                value = self.input.read(size)
                if len(value) != size or self.input.read(2) != b"\r\n":
                    raise ValueError("incomplete Redis bulk reply")
                return {"bulk": list(value)}
            case b"*":
                size = int(data)
                return {"nullArray": True} if size == -1 else [self.read_reply() for _ in range(size)]
            case _:
                raise ValueError(f"unexpected Redis reply: {line!r}")

    def request(self, *argv):
        request = [f"*{len(argv)}\r\n".encode()]
        for arg in argv:
            request += [f"${len(arg)}\r\n".encode(), arg, b"\r\n"]
        self.connection.sendall(b"".join(request))
        return self.read_reply()

    def lookup(self, key):
        match kind := self.request(b"TYPE", key):
            case "none":
                return None
            case "string":
                return {"string": self.request(b"GET", key)["bulk"]}
            case "list":
                return {"list": [item["bulk"] for item in self.request(b"LRANGE", key, b"0", b"-1")]}
            case _:
                raise ValueError(f"unexpected value type for {key!r}: {kind!r}")


def connect(path):
    for _ in range(100):
        connection = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        connection.settimeout(3)
        try:
            connection.connect(str(path))
            return connection
        except (FileNotFoundError, ConnectionRefusedError):
            connection.close()
            time.sleep(0.05)
    raise TimeoutError("Redis did not open its Unix socket")


def check_bindings(cases, reference):
    bindings = tomllib.loads((C1 / "data-bindings.toml").read_text())
    inventory = json.loads((C1 / "inventory.json").read_text())
    rows = {row["name"]: row for row in inventory["commands"]}
    areas = tomllib.loads((C1 / "coverage.toml").read_text())["area"]
    forms = bindings["forms"]

    names = [form["inventory_entry"] for form in forms]
    assert len(names) == len(set(names))
    assert set(names) == {bytes(case["argv"][0]).decode().lower() for case in cases}
    assert bindings["profile"]["release"] == inventory["release"] == reference["release"]
    assert inventory["server_commit"] == reference["server"]["commit"]
    source = (ROOT / bindings["model"]["defs"]).read_text()
    for form in forms:
        row = rows[form["inventory_entry"]]
        assert bindings["profile"]["inventory_profile"] in row["profiles"]
        assert row["source"] in form["redis_source"]
        assert row["family"] in areas[form["area"]]["families"]
        assert any(line.startswith(f'  | {form["constructor"]} (') for line in source.splitlines())
        assert form["coverage"] in {"full", "partial"}
        assert bool(form.get("excluded_forms")) == (form["coverage"] == "partial")


def check_model(cases, path, reference):
    release = reference["release"]
    vector = reference["vector-sets"]
    with connect(path) as connection:
        client = Client(connection)
        info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
        assert f"redis_version:{release}".encode() in info
        assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
        modules = client.request(b"MODULE", b"LIST")
        seen = {}
        for fields in modules:
            module = {bytes(key["bulk"]): value for key, value in zip(fields[::2], fields[1::2])}
            seen[bytes(module[b"name"]["bulk"]).decode("ascii")] = module[b"ver"]
        assert seen == {vector["runtime_name"]: vector["runtime_version"]}, seen
        for index, case in enumerate(cases, 1):
            argv = [bytes(arg) for arg in case["argv"]]
            actual = client.request(*argv)
            assert actual == case["reply"], (index, argv, actual, case["reply"])
            actual_count = client.request(b"DBSIZE")
            expected_count = sum(item["value"] is not None for item in case["store"])
            assert actual_count == expected_count, (index, argv, actual_count, expected_count)
            for item in case["store"]:
                key, expected = bytes(item["key"]), item["value"]
                actual = client.lookup(key)
                assert actual == expected, (index, argv, key, actual, expected)


def lean_cases(fixture):
    result = subprocess.run(
        [os.environ.get("LAKE", "lake"), "env", "lean", "-DwarningAsError=true", "--run",
         TEST / fixture],
        stdout=subprocess.PIPE, text=True, cwd=ROOT,
    )
    if result.returncode:
        raise SystemExit(result.stdout or result.returncode)
    return [json.loads(line) for line in result.stdout.splitlines()]


def check_redis(cases, reference, *config):
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-data-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host",
            "--platform", runtime["platform"], "--entrypoint", "redis-server",
            "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no", "--proto-max-bulk-len", "1048576",
            *config,
        ], text=True).strip()
        try:
            check_model(cases, Path(directory) / "redis.sock", reference)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)
    print(f"Redis {reference['release']}: matched reply and logical store after {len(cases)} steps")


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    cases = lean_cases("Differential.lean")
    check_bindings(cases, reference)
    check_redis(cases, reference)


if __name__ == "__main__":
    main()
