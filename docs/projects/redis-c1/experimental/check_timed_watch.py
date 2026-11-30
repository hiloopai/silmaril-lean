#!/usr/bin/env python3
"""Check the timed WATCH coverage and probe the pinned two-client runtime."""

import argparse
import json
from pathlib import Path
import subprocess
import time
import tomllib

from check_timed_session import HERE, check_coverage, run_probe

OK = (b"+", b"OK")
QUEUED = (b"+", b"QUEUED")
PONG = (b"+", b"PONG")
NULL_EXEC = (b"*", b"-1")


def milliseconds(client):
    seconds, micros = client.expect(lambda reply: len(reply) == 2, "TIME")
    return 1000 * int(seconds) + int(micros) // 1000


def eventually(check, description):
    end = time.monotonic() + 5
    while not check():
        if time.monotonic() >= end:
            raise AssertionError(description)
        time.sleep(0.01)


def arm(a, b, key):
    """Check that WATCH took place on the intended side of the deadline."""
    for _ in range(5):
        b.expect(OK, "SET", key, "value")
        deadline = milliseconds(b) + 300
        b.expect(1, "PEXPIREAT", key, deadline)
        a.expect(OK, "WATCH", key)
        if milliseconds(b) <= deadline:
            return deadline
        a.expect(OK, "UNWATCH")
    raise AssertionError("could not establish WATCH before the deadline")


def queue(a, *command):
    a.expect(OK, "MULTI")
    a.expect(QUEUED, *command)


def probe_expiration(a, b):
    # Check when a watched key becomes stale, with or without a removal.
    for case in ("retained", "passive", "active", "queue-dirty"):
        b.expect(OK, "DEBUG", "SET-ACTIVE-EXPIRE", 0)
        b.expect(OK, "FLUSHDB")
        deadline = arm(a, b, "target")
        queue(a, "SET", "marker", "executed")
        if case == "queue-dirty":
            a.expect(lambda error: error[0] == b"-" and b"wrong number" in error[1], "GET")
        eventually(lambda: milliseconds(b) > deadline, "deadline did not elapse")
        b.expect(1, "DBSIZE")
        if case == "passive":
            b.expect(None, "GET", "target")
            b.expect(0, "DBSIZE")
        if case == "active":
            b.expect(OK, "DEBUG", "SET-ACTIVE-EXPIRE", 1)
            eventually(lambda: b.expect(lambda n: n in (0, 1), "DBSIZE") == 0,
                       "active expiration did not remove target")
        if case == "queue-dirty":
            a.expect(lambda err: err[0] == b"-" and err[1].startswith(b"EXECABORT "), "EXEC")
        else:
            a.expect(NULL_EXEC, "EXEC")
        b.expect(1 if case in ("retained", "queue-dirty") else 0, "DBSIZE")
        b.expect(None, "GET", "marker")
        queue(a, "PING")
        a.expect([PONG], "EXEC")

    # A previously stale registration survives removal, then a new SET invalidates it.
    for case in ("retained", "passive", "active", "recreated"):
        b.expect(OK, "DEBUG", "SET-ACTIVE-EXPIRE", 0)
        b.expect(OK, "FLUSHDB")
        b.expect(OK, "SET", "target", "old")
        b.expect(1, "PEXPIRE", "target", 100)
        after_assignment = milliseconds(b) + 100
        eventually(lambda: milliseconds(b) > after_assignment, "deadline did not elapse")
        b.expect(1, "DBSIZE")
        a.expect(OK, "WATCH", "target")
        b.expect(1, "DBSIZE")
        if case == "passive":
            b.expect(0, "PERSIST", "target")
            b.expect(0, "DBSIZE")
        if case == "active":
            b.expect(OK, "DEBUG", "SET-ACTIVE-EXPIRE", 1)
            eventually(lambda: b.expect(lambda n: n in (0, 1), "DBSIZE") == 0,
                       "active expiration did not remove the stale key")
        if case == "recreated":
            b.expect(OK, "SET", "target", "new")
        queue(a, "PING")
        a.expect(NULL_EXEC if case == "recreated" else [PONG], "EXEC")
    print("WATCH before/after expiry, retained/active/passive paths, recreation and queue precedence")


def probe_mutations(a, b):
    b.expect(OK, "DEBUG", "SET-ACTIVE-EXPIRE", 0)
    b.expect(OK, "FLUSHDB")
    b.expect(OK, "SET", "target", "value")
    a.expect(OK, "WATCH", "target")
    b.expect(0, "PERSIST", "target")
    b.expect(0, "PEXPIRE", "target", 60000, "XX")
    b.expect(lambda error: error[0] == b"-", "PEXPIRE", "target", "bad")
    queue(a, "PING")
    a.expect([PONG], "EXEC")

    deadline = milliseconds(b) + 60000
    for command in (("PEXPIREAT", "target", deadline), ("PEXPIREAT", "target", deadline),
                    ("PERSIST", "target"), ("PEXPIRE", "target", 0)):
        a.expect(OK, "WATCH", "target")
        b.expect(1, *command)
        queue(a, "PING")
        a.expect(NULL_EXEC, "EXEC")
    b.expect(0, "DBSIZE")
    print("Successful expiry writes, same-deadline assignment, PERSIST and immediate deletion invalidate")


def probe_snapshot_and_database(a, b):
    a.expect(OK, "FLUSHDB")
    a.expect(OK, "SET", "target", "zero")
    b.expect(OK, "SELECT", 1)
    b.expect(OK, "FLUSHDB")
    b.expect(OK, "SET", "target", "one")
    b.expect(OK, "WATCH", "target")
    a.expect(OK, "WATCH", "target")
    queue(a, "SELECT", 1)
    a.expect(QUEUED, "PEXPIRE", "target", 100)
    # Test fixture only. The delay is longer than the planned TTL.
    a.expect(QUEUED, "DEBUG", "SLEEP", "0.2")
    a.expect(QUEUED, "PTTL", "target")
    a.expect(QUEUED, "GET", "target")
    b.expect(-1, "PTTL", "target")
    a.expect([OK, 1, OK, 100, b"one"], "EXEC")
    queue(b, "PING")
    b.expect(NULL_EXEC, "EXEC")
    b.expect(1, "DBSIZE")  # With active expiry disabled, peer abort did not perform cleanup.
    b.expect(None, "GET", "target")
    a.expect(OK, "SELECT", 0)
    a.expect(b"zero", "GET", "target")

    # The registration captures its database even after SELECT.
    a.expect(OK, "WATCH", "target")
    a.expect(OK, "SELECT", 1)
    b.expect(OK, "SET", "target", "one-again")
    b.expect(1, "PEXPIRE", "target", 0)
    queue(a, "PING")
    a.expect([PONG], "EXEC")
    print("Queued SELECT and expiry use the EXEC snapshot. Same-name keys in other DBs stay isolated.")


def probe(a, b, release):
    version = f"redis_version:{release}".encode()
    a.expect(lambda reply: version in reply.splitlines(), "INFO", "server")
    probe_expiration(a, b)
    probe_mutations(a, b)
    probe_snapshot_and_database(a, b)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="validate coverage against the pinned checkout")
    parser.add_argument("--source-only", action="store_true", help="skip the Docker probe")
    args = parser.parse_args()
    if args.source_only and args.source is None:
        parser.error("--source-only requires --source")
    shard = tomllib.loads((HERE / "timed-watch.toml").read_text())
    reference = json.loads((HERE / shard["reference"]).read_text())
    if args.source:
        check_coverage(args.source, shard, reference)
        commit = reference["server"]["commit"]
        for path, tests in shard["upstream_cases"].items():
            source = subprocess.check_output(
                ["git", "-C", args.source, "show", f"{commit}:{path}"], text=True)
            for name in tests:
                if f"test {{{name}}}" not in source:
                    raise ValueError(f"{path}: missing upstream test {name!r}")
    if not args.source_only:
        run_probe(reference, probe)


if __name__ == "__main__":
    main()
