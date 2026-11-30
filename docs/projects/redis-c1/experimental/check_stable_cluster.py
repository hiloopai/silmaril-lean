#!/usr/bin/env python3
"""Check pinned source anchors and replay stable routing on three Redis primaries."""

import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import re
import socket
import subprocess
import tempfile
import time
import tomllib

from check_atomic_script import expect


HERE = Path(__file__).resolve().parent
OK = (b"+", b"OK")
NULL = (b"$", b"-1")
CROSSSLOT = (b"-", b"CROSSSLOT Keys in request don't hash to the same slot")
WRONGTYPE = (b"-", b"WRONGTYPE Operation against a key holding the wrong kind of value")
BINARY_KEY = b"\xff{\x00\xff}\x00"
SLOT_VECTORS = (
    (b"", 0), (b"123456789", 12739), (b"foo", 12182), (b"{bar", 4015),
    (b"foo{}{bar}", 8363), (b"foo{{bar}}zap", 4015), (b"}foo{bar}{zap}", 5061),
    (BINARY_KEY, 7920), (b"\x00\xff", 7920),
)


def check_source(source, shard, reference):
    def git(*args):
        return subprocess.check_output(["git", "-C", source, *args], text=True)

    commit = reference["server"]["commit"]
    if git("rev-parse", "HEAD").strip() != commit:
        raise ValueError(f"expected Redis source at {commit}")
    coverage = tomllib.loads((HERE.parent / "coverage.toml").read_text())
    if "experimental/stable-cluster.toml" not in coverage["shards"] or shard["area"] not in coverage["area"]:
        raise ValueError("stable Cluster shard is missing from the coverage ledger")
    for name, arity in shard["registry_arities"].items():
        entry = json.loads(git("show", f"{commit}:src/commands/{name}.json"))[name.upper()]
        (spec,) = entry["key_specs"]
        last = -1 if name == "del" else 0
        if (entry["arity"] != arity or spec["begin_search"] != {"index": {"pos": 1}}
                or spec["find_keys"] != {"range": {"lastkey": last, "step": 1, "limit": 0}}):
            raise ValueError(f"{name}: registry arity or key spec differs")
    for path, symbols in shard["source"].items():
        code = git("show", f"{commit}:{path}")
        for symbol in symbols:
            if not re.search(rf"^\w[\w *]*\b{re.escape(symbol)}\([^;{{}}]*\)\s*{{", code, re.M):
                raise ValueError(f"{path}: definition of {symbol} is missing")
    for path in shard["evidence"].values():
        if not (HERE.parents[3] / path).is_file():
            raise ValueError(f"missing shard evidence: {path}")
    print("Source: pinned registry arities, key specs and routing/handler anchors passed")


def reserve_ports():
    with ExitStack() as stack:
        ports = []
        for _ in range(6):
            sock = stack.enter_context(socket.socket())
            sock.bind(("127.0.0.1", 0))
            ports.append(sock.getsockname()[1])
        return ports


def connect(stack, port):
    deadline = time.monotonic() + 10
    while True:
        try:
            connection = stack.enter_context(socket.create_connection(("127.0.0.1", port), timeout=2))
            reader = stack.enter_context(connection.makefile("rb"))
            return lambda wanted, *argv: expect(connection, reader, wanted, *argv)
        except ConnectionRefusedError:
            if time.monotonic() >= deadline:
                raise
            time.sleep(0.025)


def ready(reply):
    return (reply[0] == b"$"
            and {b"cluster_state:ok", b"cluster_slots_assigned:16384", b"cluster_size:3"}
            <= set(reply[1].splitlines()))


def wait_ready(nodes):
    deadline = time.monotonic() + 20
    while True:
        states = []
        for node in nodes:
            node(lambda reply: states.append(ready(reply)) or True, "CLUSTER", "INFO")
        if all(states):
            return
        if time.monotonic() >= deadline:
            raise RuntimeError("the three primaries did not reach full coverage and cluster_state:ok")
        time.sleep(0.05)


def probe(nodes, ports):
    left, middle, right = nodes
    for key, slot in SLOT_VECTORS:
        left((b":", str(slot).encode()), "CLUSTER", "KEYSLOT", key)
    print(f"Live KEYSLOT: {len(SLOT_VECTORS)} vectors, including binary, empty and extra braces")

    a, b = b"{bar}left", b"{bar}right"
    value = b"\xff\x00"
    moved_a = (b"-", f"MOVED 5061 127.0.0.1:{ports[0]}".encode())
    left(OK, "SET", a, value)
    left(OK, "SET", b, b"\x02")
    right(OK, "SET", b"foo", b"\x03")
    left(OK, "SET", b"baz", b"same owner, separate slot")
    left((b"$", value), "GET", a)
    right(moved_a, "LPOP", a)
    left(WRONGTYPE, "LPOP", a)
    right(moved_a, "SET", a, b"\x01")

    right(CROSSSLOT, "DEL", a, a, b"foo")  # First key is remote.
    left(CROSSSLOT, "DEL", a, b"baz")     # Both slots have the same owner.
    left((b"$", value), "GET", a)
    left((b"$", b"\x02"), "GET", b)
    left((b"$", b"same owner, separate slot"), "GET", b"baz")
    right((b"$", b"\x03"), "GET", b"foo")

    delete = ("DEL", a, b, a, b"{bar}missing", b)
    right(moved_a, *delete)
    left((b":", b"2"), *delete)
    left(NULL, "GET", a)
    left(NULL, "GET", b)
    right((b"$", b"\x03"), "GET", b"foo")

    middle((b":", b"2"), "LPUSH", BINARY_KEY, "tail", "head")
    middle((b"$", b"head"), "LPOP", BINARY_KEY)
    middle((b"$", b"tail"), "LPOP", BINARY_KEY)
    middle(NULL, "LPOP", BINARY_KEY)
    print("Live dispatch: local handlers, MOVED payload, CROSSSLOT precedence, duplicate DEL and store observations")


def run_live(reference):
    runtime = reference["runtime"]
    ports = reserve_ports()
    with tempfile.TemporaryDirectory(prefix="redis-stable-cluster-") as directory, ExitStack() as stack:
        nodes = []
        for index, (start, end) in enumerate(((0, 5460), (5461, 10922), (10923, 16383))):
            work = Path(directory) / str(index)
            work.mkdir()
            container = subprocess.check_output([
                "docker", "run", "--detach", "--rm", "--network", "host",
                "--user", f"{os.getuid()}:{os.getgid()}", "--platform", runtime["platform"],
                "--mount", f"type=bind,src={work},dst=/probe", "--entrypoint", "redis-server",
                runtime["image"], "--bind", "127.0.0.1", "--port", str(ports[index]),
                "--cluster-enabled", "yes", "--cluster-port", str(ports[index + 3]),
                "--cluster-announce-ip", "127.0.0.1", "--cluster-bus-port-protected-mode", "no",
                "--cluster-require-full-coverage", "yes", "--save", "", "--appendonly", "no",
                "--dir", "/probe",
            ], text=True).strip()
            stack.callback(subprocess.run, ["docker", "stop", "--time", "1", container],
                           stdout=subprocess.DEVNULL, check=True)
            node = connect(stack, ports[index])
            node(lambda reply: reply[0] == b"$"
                 and f"redis_version:{reference['release']}".encode() in reply[1].splitlines(),
                 "INFO", "server")
            node(OK, "CLUSTER", "ADDSLOTSRANGE", str(start), str(end))
            nodes.append(node)
        for index in (1, 2):
            nodes[0](OK, "CLUSTER", "MEET", "127.0.0.1", str(ports[index]), str(ports[index + 3]))
        wait_ready(nodes)
        probe(nodes, ports)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="check a pinned upstream source checkout")
    parser.add_argument("--live", action="store_true", help="run the pinned Docker image")
    args = parser.parse_args()
    if not args.source and not args.live:
        parser.error("select --source, --live, or both")
    reference = json.loads((HERE.parent / "reference.json").read_text())
    if args.source:
        shard = tomllib.loads((HERE / "stable-cluster.toml").read_text())
        check_source(args.source, shard, reference)
    if args.live:
        run_live(reference)


if __name__ == "__main__":
    main()
