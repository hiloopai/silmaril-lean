#!/usr/bin/env python3
"""Check the experimental EVAL coverage anchors and replay its typed Redis probes."""

import argparse
import json
import os
from pathlib import Path
import re
import socket
import subprocess
import tempfile
import time
import tomllib


HERE = Path(__file__).resolve().parent
SHARD = "experimental/atomic-script.toml"
OK = (b"+", b"OK")
WRONG_TYPE = b"WRONGTYPE Operation against a key holding the wrong kind of value"


def check_coverage(source, shard, reference):
    def git(*args):
        return subprocess.check_output(["git", "-C", source, *args], text=True)

    commit = reference["server"]["commit"]
    inventory = json.loads((HERE.parent / "inventory.json").read_text())
    coverage = tomllib.loads((HERE.parent / "coverage.toml").read_text())
    if (git("rev-parse", "HEAD").strip() != commit or inventory["server_commit"] != commit
            or inventory["release"] != reference["release"]
            or inventory["runtime_image"] != reference["runtime"]["image"]):
        raise ValueError("Redis source, inventory and runtime pins differ")
    if SHARD not in coverage["shards"] or shard["area"] not in coverage["area"]:
        raise ValueError("EVAL shard is missing from the coverage ledger")
    rows = {row["name"]: row for row in inventory["commands"] if "standalone-core" in row["profiles"]}
    for name, arity in shard["registry_arities"].items():
        row = rows[name]
        entry = json.loads(git("show", f'{commit}:{row["source"]}'))[name.upper()]
        if entry["arity"] != arity or row["arity"] != arity or entry["function"] != row["handler"]:
            raise ValueError(f"{name}: pinned registry entry differs from the shard")
    for path, symbols in shard["source"].items():
        code = git("show", f"{commit}:{path}")
        for symbol in symbols:
            if not re.search(rf"^\w[\w *]*\b{re.escape(symbol)}\([^\n]*\) *{{", code, re.M):
                raise ValueError(f"{path}: definition of {symbol} is missing")
    for path, names in shard["upstream_tests"].items():
        code = git("show", f"{commit}:{path}")
        for name in names:
            if f"test {{{name}}}" not in code:
                raise ValueError(f"{path}: test {name!r} is missing")
    for path in shard["evidence"].values():
        if not (HERE.parents[3] / path).is_file():
            raise ValueError(f"missing shard evidence: {path}")
    print(f"Coverage: {len(shard['registry_arities'])} pinned Redis entries and source/test anchors")


def expect(connection, reader, wanted, *argv):
    args = [arg.encode() if isinstance(arg, str) else arg for arg in argv]
    connection.sendall(f"*{len(args)}\r\n".encode() + b"".join(
        f"${len(arg)}\r\n".encode() + arg + b"\r\n" for arg in args
    ))
    line = reader.readline()
    if not line.endswith(b"\r\n"):
        raise ValueError(f"truncated Redis response to {argv!r}: {line!r}")
    kind, payload = line[:1], line[1:-2]
    if kind == b"$" and payload != b"-1":
        length = int(payload)
        body = reader.read(length + 2)
        if len(body) != length + 2 or not body.endswith(b"\r\n"):
            raise ValueError(f"truncated Redis bulk response to {argv!r}")
        payload = body[:-2]
    actual = (kind, payload)
    if not (wanted(actual) if callable(wanted) else actual == wanted):
        raise AssertionError(f"{argv!r}: expected {wanted!r}, received {actual!r}")


def probe(connection, reader, release):
    def check(wanted, *argv):
        expect(connection, reader, wanted, *argv)

    def eval_(wanted, lua, *args):
        check(wanted, "EVAL", lua, *args)

    null = (b"$", b"-1")
    check(lambda r: r[0] == b"$" and f"redis_version:{release}".encode() in r[1].splitlines(),
          "INFO", "server")

    # twoWrites and listHandlers in Script/Checks.lean.
    pair = ("2", "a", "b", "one", "two")
    write_a = "redis.call('SET', KEYS[1], ARGV[1]); "
    write_b = "redis.call('SET', KEYS[2], ARGV[2]); "
    eval_((b"$", b"one"), write_a + write_b + "return redis.call('GET', KEYS[1])", *pair)
    check((b"$", b"one"), "GET", "a")
    check((b"$", b"two"), "GET", "b")
    eval_((b":", b"1"), "redis.call('LPUSH', KEYS[1], 'tail', 'head'); "
          "redis.call('LPOP', KEYS[1]); return redis.call('DEL', KEYS[1], KEYS[1])", "1", "items")
    check(null, "LPOP", "items")

    # unhandled and protectedDiscard differ only in how the middle call is made.
    check((b":", b"2"), "DEL", "a", "b")
    return_write_b = "return redis.call('SET', KEYS[2], ARGV[2])"
    eval_(lambda r: r[0] == b"-" and r[1].startswith(WRONG_TYPE + b" script: "),
          write_a + "redis.call('LPOP', KEYS[1]); " + return_write_b, *pair)
    check((b"$", b"one"), "GET", "a")
    check(null, "GET", "b")
    check((b":", b"1"), "DEL", "a")
    eval_(OK, write_a + "redis.pcall('LPOP', KEYS[1]); " + return_write_b, *pair)
    check((b"$", b"one"), "GET", "a")
    check((b"$", b"two"), "GET", "b")

    # protectedBranch, protectedBranchOnMissing, returnedError and missingAndNil.
    check((b":", b"1"), "DEL", "b")
    branch = ("local r = redis.pcall('LPOP', KEYS[1]); "
              "if type(r) == 'table' and r.err then " + write_b +
              "return redis.call('GET', KEYS[2]) end; return 'OK'")
    eval_((b"$", b"two"), branch, *pair)
    check((b"$", b"two"), "GET", "b")
    eval_((b"-", WRONG_TYPE), "return redis.pcall('LPOP', KEYS[1])", *pair)
    check((b":", b"2"), "DEL", "a", "b")
    eval_((b"$", b"OK"), branch, *pair)
    check(null, "GET", "b")
    eval_(null, "return redis.call('GET', KEYS[1])", *pair)
    eval_(null, "return nil", *pair)
    # Inspect the internal missing value before its conversion back to null.
    eval_((b":", b"1"), "return redis.call('GET', KEYS[1]) == false", *pair)

    # keyOperands exercises literal and ARGV keys even with numkeys = 0.
    key, value = b"\x00\xff", b"\xff\x00"
    eval_(OK, "redis.call('SET', 'literal', ARGV[2]); return redis.call('SET', ARGV[1], ARGV[2])",
          "0", key, value)
    check((b"$", value), "GET", "literal")
    check((b"$", value), "GET", key)
    print(f"Live: mapped EVAL cases and typed replies passed on Redis OSS {release}")


def run_probes(reference):
    runtime = reference["runtime"]
    with tempfile.TemporaryDirectory(prefix="redis-atomic-script-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--detach", "--rm", "--network", "host",
            "--user", f"{os.getuid()}:{os.getgid()}", "--platform", runtime["platform"],
            "--mount", f"type=bind,src={directory},dst=/probe", "--entrypoint", "redis-server",
            runtime["image"], "--port", "0", "--unixsocket", "/probe/redis.sock",
            "--unixsocketperm", "700", "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            path = str(Path(directory) / "redis.sock")
            deadline = time.monotonic() + 10
            with socket.socket(socket.AF_UNIX) as connection:
                connection.settimeout(5)
                while True:
                    try:
                        connection.connect(path)
                        break
                    except (FileNotFoundError, ConnectionRefusedError):
                        if time.monotonic() >= deadline:
                            raise
                        time.sleep(0.025)
                with connection.makefile("rb") as reader:
                    probe(connection, reader, reference["release"])
        finally:
            subprocess.run(["docker", "stop", "--time", "1", container],
                           stdout=subprocess.DEVNULL, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="check a pinned Redis source checkout")
    parser.add_argument("--live", action="store_true", help="run EVAL on the pinned Docker image")
    args = parser.parse_args()
    if not (args.source or args.live):
        parser.error("specify --source, --live, or both")
    shard = tomllib.loads((HERE.parent / SHARD).read_text())
    reference = json.loads((HERE / shard["reference"]).read_text())
    if args.source:
        check_coverage(args.source, shard, reference)
    if args.live:
        run_probes(reference)


if __name__ == "__main__":
    main()
