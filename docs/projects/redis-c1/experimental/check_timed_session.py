#!/usr/bin/env python3
"""Check the timed-session shard and probe two connections on the pinned image."""

import argparse
import json
from pathlib import Path
import re
import socket
import subprocess
import tempfile
import time
import tomllib


HERE = Path(__file__).resolve().parent


def check_coverage(source, shard, reference):
    commit = reference["server"]["commit"]
    inventory = json.loads((HERE / shard["inventory"]).read_text())

    def git(*args):
        return subprocess.check_output(["git", "-C", source, *args], text=True)

    if git("rev-parse", "HEAD").strip() != commit or inventory["server_commit"] != commit:
        raise ValueError(f"expected both Redis source and inventory at {commit}")
    forms = {name: arity for family in shard["forms"].values() for name, arity in family.items()}
    rows = {row["name"]: row for row in inventory["commands"] if "standalone-core" in row["profiles"]}
    for name, arity in forms.items():
        row = rows[name]
        path = f"src/commands/{name}.json"
        if row["arity"] != arity or row["source"] != path:
            raise ValueError(f"{name} differs from the pinned standalone inventory")
        git("cat-file", "-e", f"{commit}:{path}")
    for path, symbols in shard["source"].items():
        code = git("show", f"{commit}:{path}")
        for symbol in symbols:
            if not re.search(rf"^\w[\w *]*\b{re.escape(symbol)}\([^;{{}}]*\)\s*{{", code, re.M):
                raise ValueError(f"{path}: definition for {symbol} is missing")
    for path in shard["evidence"]["upstream_tests"]:
        git("cat-file", "-e", f"{commit}:{path}")
    for path in shard["projection"]:
        if not (HERE / path).is_file():
            raise ValueError(f"missing predecessor shard {path}")
    for field in ("defs", "theorems", "checks", "probe"):
        if not (HERE.parents[3] / shard["evidence"][field]).is_file():
            raise ValueError(f"missing coverage evidence: {field}")
    print(f"Coverage shard matches {len(forms)} command entries and their pinned sources")


class Client:
    def __init__(self, connection):
        self.connection = connection
        self.input = connection.makefile("rb")

    def expect(self, wanted, *arguments):
        parts = [str(arg).encode() for arg in arguments]
        request = f"*{len(parts)}\r\n".encode() + b"".join(
            f"${len(part)}\r\n".encode() + part + b"\r\n" for part in parts
        )
        self.connection.sendall(request)
        result = self.read_reply(arguments)
        if not (wanted(result) if callable(wanted) else wanted == result):
            raise AssertionError(f"{arguments}: expected {wanted!r}, got {result!r}")
        return result

    def read_reply(self, arguments):
        line = self.input.readline()
        if not line.endswith(b"\r\n"):
            raise ValueError(f"truncated Redis response to {arguments}: {line!r}")
        kind, payload = line[:1], line[1:-2]
        if kind == b"$":
            length = int(payload)
            if length >= 0:
                body = self.input.read(length + 2)
                if len(body) != length + 2 or not body.endswith(b"\r\n"):
                    raise ValueError(f"truncated Redis bulk response to {arguments}")
                result = body[:-2]
            else:
                result = None
        elif kind == b":":
            result = int(payload)
        elif kind == b"*":
            length = int(payload)
            result = [self.read_reply(arguments) for _ in range(length)] if length >= 0 else (kind, payload)
        else:
            result = (kind, payload)
        return result


def connect(path, server):
    deadline = time.monotonic() + 10
    while True:
        if server.poll() is not None:
            raise RuntimeError("Redis container exited before accepting connections")
        connection = socket.socket(socket.AF_UNIX)
        connection.settimeout(5)
        try:
            connection.connect(path)
            return connection
        except (FileNotFoundError, ConnectionRefusedError):
            connection.close()
            if time.monotonic() >= deadline:
                raise
            time.sleep(0.025)


def probe(a, b, release):
    ok = (b"+", b"OK")
    version = f"redis_version:{release}\r\n".encode()
    a.expect(lambda reply: version in reply.splitlines(keepends=True), "INFO", "server")
    a.expect(ok, "DEBUG", "SET-ACTIVE-EXPIRE", 0)
    a.expect(ok, "SET", "shared", "zero")
    b.expect(b"zero", "GET", "shared")
    b.expect(ok, "SELECT", 1)
    b.expect(None, "GET", "shared")
    b.expect(ok, "SET", "shared", "one")
    b.expect(1, "PEXPIRE", "shared", 60000, "NX")
    b.expect(0, "PEXPIRE", "shared", 90000, "NX")
    b.expect((b"-", b"ERR DB index is out of range"), "SELECT", 2)
    a.expect(-1, "PTTL", "shared")
    a.expect(1, "PEXPIRE", "shared", 50, "NX")
    time.sleep(0.12)
    a.expect(1, "DBSIZE")
    b.expect(b"one", "GET", "shared")
    b.expect(lambda ttl: 0 < ttl <= 60000, "PTTL", "shared")
    a.expect(None, "GET", "shared")
    a.expect(0, "DBSIZE")
    b.expect(1, "PERSIST", "shared")
    b.expect(-1, "PTTL", "shared")
    b.expect((b"+", b"PONG"), "PING")
    b.expect(b"hello", "ECHO", "hello")
    a.expect(ok, "SET", "items", "string")
    b.expect(2, "LPUSH", "items", "tail", "head")
    b.expect(b"head", "LPOP", "items")
    b.expect(1, "DEL", "items", "items")
    a.expect(b"string", "GET", "items")
    a.expect(1, "DEL", "items")
    print("Two live connections: SELECT routing, passive expiry, PERSIST, core operations, PING and ECHO")

    a.expect(ok, "SET", "shared", "zero-again")
    b.expect(1, "PEXPIRE", "shared", 50)
    time.sleep(0.12)
    b.expect(1, "DBSIZE")
    a.expect(ok, "DEBUG", "SET-ACTIVE-EXPIRE", 1)
    deadline = time.monotonic() + 5
    while b.expect(lambda count: count in (0, 1), "DBSIZE") != 0:
        if time.monotonic() >= deadline:
            raise AssertionError("DB 1 retained the expired key after enabling active expiry")
        time.sleep(0.025)
    a.expect(1, "DBSIZE")
    a.expect(b"zero-again", "GET", "shared")
    print("Active expiry removed DB 1's retained key while DB 0 kept the same key name")


def run_probe(reference, probe):
    runtime = reference["runtime"]
    with tempfile.TemporaryDirectory(prefix="redis-c1-") as directory:
        server = subprocess.Popen([
            "docker", "run", "--rm", "--network", "host", "--platform", runtime["platform"],
            "--mount", f"type=bind,src={directory},dst=/probe", "--entrypoint", "redis-server",
            runtime["image"], "--port", "0", "--unixsocket", "/probe/redis.sock",
            "--databases", "2", "--save", "", "--appendonly", "no",
            "--enable-debug-command", "local", "--dir", "/probe",
        ], stdout=subprocess.DEVNULL)
        try:
            path = str(Path(directory) / "redis.sock")
            with connect(path, server) as first, connect(path, server) as second:
                a, b = Client(first), Client(second)
                try:
                    probe(a, b, reference["release"])
                finally:
                    a.input.close()
                    b.input.close()
        finally:
            if server.poll() is None:
                server.terminate()
            server.wait(timeout=10)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="also check the shard against a pinned Redis checkout")
    args = parser.parse_args()
    shard = tomllib.loads((HERE / "timed-session.toml").read_text())
    reference = json.loads((HERE / shard["reference"]).read_text())
    if args.source:
        check_coverage(args.source, shard, reference)
    run_probe(reference, probe)


if __name__ == "__main__":
    main()
