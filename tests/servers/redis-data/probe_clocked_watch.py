#!/usr/bin/env python3
"""Functional RESP2 checks for the clocked WATCH profile on pinned Redis 8.12.0.

Run from the checkout with python3 -B tests/servers/redis-data/probe_clocked_watch.py.
Each scenario starts a fresh local server on a private Unix socket. The JSONL
contains exact request and reply octets. DEBUG and TIME are harness inputs
outside the replay grammar. Expiry probes observe elapsed deadlines and
eventual scheduler outcomes. Exact snapshots and explicit samples are checked
in ClockedTransaction.Watch.Wire.Checks. Pass --replay to also check the raw
transcripts of the four clock-independent scenarios with the Lean runner.
Build +Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Resp2.Thms first.
"""

import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import time

from check import C1, Client, connect
from probe_clocked_session import RecordedInput, emit
from probe_wire_clocked_exec import time_ms


NULL = b"$-1\r\n"
NULL_EXEC = b"*-1\r\n"
EMPTY_EXEC = b"*0\r\n"
OK = b"+OK\r\n"
QUEUED = b"+QUEUED\r\n"
EXEC_ABORT = b"-EXECABORT Transaction discarded because of previous errors.\r\n"
BAD_EXEC = b"-EXECABORT Transaction discarded because of: wrong number of arguments for 'exec' command\r\n"
WATCH_IN_MULTI = b"-ERR WATCH inside MULTI is not allowed\r\n"
EXEC_IDLE = b"-ERR EXEC without MULTI\r\n"
DISCARD_IDLE = b"-ERR DISCARD without MULTI\r\n"


def arity(name):
    return f"-ERR wrong number of arguments for '{name}' command\r\n".encode()


def bulk(payload):
    return f"${len(payload)}\r\n".encode() + payload + b"\r\n"


def integer(value):
    return f":{value}\r\n".encode()


def array(*replies):
    return f"*{len(replies)}\r\n".encode() + b"".join(replies)


def exchange(client, wire, expected):
    client.input.raw.clear()
    client.connection.sendall(wire)
    parsed = client.read_reply()
    raw = bytes(client.input.raw)
    client.capture.append((client.index, wire, raw))
    emit(client=client.name, request_hex=wire.hex(), resp2_hex=raw.hex())
    if expected is not None:
        assert raw == expected, (client.name, wire, expected, raw)
    return parsed


def request(client, expected, *argv):
    args = [word.encode("ascii") if isinstance(word, str) else word for word in argv]
    frame = f"*{len(args)}\r\n".encode() + b"".join(map(bulk, args))
    return exchange(client, frame, expected)


def controls(a, b, _):
    request(a, OK, "SET", "k", "same")
    request(a, OK, "WATCH", "k")
    request(a, EXEC_IDLE, "EXEC")
    request(a, DISCARD_IDLE, "DISCARD")
    request(b, OK, "SET", "k", "same")
    request(a, OK, "MULTI")
    request(a, NULL_EXEC, "EXEC")

    request(a, OK, "WATCH", "k")
    request(a, BAD_EXEC, "EXEC", "extra")
    request(b, OK, "SET", "k", "same")
    request(a, OK, "MULTI")
    request(a, WATCH_IN_MULTI, "WATCH", "other")
    request(a, QUEUED, "UNWATCH")
    request(a, QUEUED, "ECHO", "body")
    request(a, array(OK, bulk(b"body")), "EXEC")
    request(a, OK, "WATCH", "k")
    request(a, OK, "MULTI")
    request(a, QUEUED, "SET", "never", "written")
    request(a, OK, "DISCARD")
    request(b, OK, "SET", "k", "same")
    request(a, OK, "MULTI")
    request(a, EMPTY_EXEC, "EXEC")
    request(a, NULL, "GET", "never")

    request(a, OK, "WATCH", "k")
    request(a, OK, "UNWATCH")
    request(b, OK, "SET", "k", "same")
    request(a, OK, "MULTI")
    request(a, EMPTY_EXEC, "EXEC")


def precedence(a, b, _):
    request(b, OK, "SET", "k", "same")
    for reject_first in (False, True):
        request(a, OK, "WATCH", "k")
        request(a, OK, "MULTI")
        request(a, QUEUED, "UNWATCH")
        request(a, QUEUED, "SET", "never", "written")
        if reject_first:
            request(a, arity("unwatch"), "UNWATCH", "extra")
        request(b, OK, "SET", "k", "same")
        if not reject_first:
            request(a, arity("watch"), "WATCH")
        request(a, QUEUED, "SET", "never", "later")
        request(a, EXEC_ABORT, "EXEC")
        request(b, NULL, "GET", "never")
        request(a, OK, "MULTI")
        request(a, EMPTY_EXEC, "EXEC")


def routing(a, b, c):
    request(a, OK, "SET", "k", "same")
    request(b, OK, "SELECT", "1")
    request(b, OK, "SET", "k", "same")
    request(a, OK, "WATCH", "k")
    request(b, OK, "WATCH", "k")
    request(c, OK, "SELECT", "1")
    request(c, OK, "WATCH", "k")
    request(c, OK, "SELECT", "0")
    request(c, OK, "MULTI")
    slots = [
        (("SELECT", "1"), OK),
        (("SELECT", "16"), b"-ERR DB index is out of range\r\n"),
        (("SET", "k", "same"), OK),
        (("GET", "k"), bulk(b"same")),
        (("PTTL", "k"), integer(-1)),
        (("PEXPIRE", "k", "bad"), b"-ERR value is not an integer or out of range\r\n"),
        (("EXPIRE", "k", "9223372036854775807"), b"-ERR invalid expire time in 'expire' command\r\n"),
        (("SETRANGE", "k", "-1", "v"), b"-ERR offset is out of range\r\n"),
        (("UNWATCH",), OK),
    ]
    for argv, _ in slots:
        request(c, QUEUED, *argv)
    request(c, array(*(reply for _, reply in slots)), "EXEC")
    request(a, OK, "MULTI")
    request(a, EMPTY_EXEC, "EXEC")
    request(b, OK, "MULTI")
    request(b, NULL_EXEC, "EXEC")
    request(c, OK, "MULTI")
    request(c, QUEUED, "GET", "k")
    request(c, array(bulk(b"same")), "EXEC")


def deadline_after_watch(a, c, key):
    deadline = time_ms(request(c, None, "TIME")) + 700
    request(c, OK, "SET", key, "value")
    request(c, integer(1), "PEXPIREAT", key, str(deadline))
    request(a, OK, "WATCH", key)
    assert time_ms(request(c, None, "TIME")) < deadline
    timeout = time.monotonic() + 5
    while time_ms(request(c, None, "TIME")) <= deadline:
        assert time.monotonic() < timeout, "Redis wall clock did not reach the deadline"
        time.sleep(0.05)


def passive(a, b, c):
    request(c, OK, "DEBUG", "SET-ACTIVE-EXPIRE", "0")
    deadline_after_watch(a, c, "overdue")
    request(a, OK, "WATCH", "overdue")
    request(a, OK, "MULTI")
    request(a, QUEUED, "GET", "overdue")
    request(a, NULL_EXEC, "EXEC")
    request(c, integer(1), "DBSIZE")
    request(b, OK, "WATCH", "overdue")
    request(c, NULL, "GET", "overdue")
    request(c, integer(0), "DBSIZE")
    request(b, OK, "MULTI")
    request(b, EMPTY_EXEC, "EXEC")

    deadline_after_watch(a, c, "recreate")
    request(b, OK, "WATCH", "recreate")
    request(c, OK, "SET", "recreate", "value")
    for client in (a, b):
        request(client, OK, "MULTI")
        request(client, NULL_EXEC, "EXEC")


def active_eventually(a, b, c):
    emit(observation="eventual runtime expiry, with no asserted sample order or equality snapshot")
    request(c, OK, "DEBUG", "SET-ACTIVE-EXPIRE", "0")
    deadline_after_watch(a, c, "scheduled")
    request(b, OK, "WATCH", "scheduled")
    request(c, integer(1), "DBSIZE")
    request(c, OK, "DEBUG", "SET-ACTIVE-EXPIRE", "1")
    timeout = time.monotonic() + 5
    while request(c, None, "DBSIZE") != 0:
        assert time.monotonic() < timeout, "Redis automatic expiry did not remove the retained key"
        time.sleep(0.05)
    request(a, OK, "MULTI")
    request(a, NULL_EXEC, "EXEC")
    request(b, OK, "MULTI")
    request(b, EMPTY_EXEC, "EXEC")


def binary_inline(a, b, _):
    exchange(a, b'WaTcH "\\x00\\xff" ""\r\n', OK)
    request(b, OK, "SET", b"\x00\xff", b"\x00\xff")
    request(a, OK, "MULTI")
    request(a, NULL_EXEC, "EXEC")
    request(a, OK, "WATCH", b"")
    request(b, OK, "SET", b"", b"")
    request(a, OK, "MULTI")
    request(a, NULL_EXEC, "EXEC")


SCENARIOS = {case.__name__: case for case in (controls, precedence, routing, passive, active_eventually, binary_inline)}


def compare_lean(name, capture):
    clients = [{"client": client, "input": [], "slots": [], "replies": []} for client in range(3)]
    for occurrence, (client, wire, reply) in enumerate(capture):
        current = clients[client]
        current["input"].extend(wire)
        current["slots"].append({"id": occurrence, "invoked": 2 * occurrence, "returned": 2 * occurrence + 1})
        current["replies"].append([occurrence, list(reply)])
    remaining = [slot["id"] for client in clients for slot in client["slots"]]
    choices = []
    for occurrence in range(len(capture)):
        position = remaining.index(occurrence)
        choices.append(position)
        remaining.pop(position)
    with TemporaryDirectory(prefix="redis-clocked-watch-replay-") as directory:
        fixture = Path(directory) / "fixture.json"
        fixture.write_text(json.dumps({"clients": clients, "choices": choices}))
        checked = subprocess.run([
            os.environ.get("LAKE", "lake"), "env", "lean", "-DautoImplicit=false",
            "-DwarningAsError=true", "--run", str(Path(__file__).with_name("ClockedWatchWireDifferential.lean")),
            str(fixture),
        ], text=True, timeout=90, capture_output=True)
        if checked.returncode:
            raise RuntimeError(checked.stdout + checked.stderr)
    emit(scenario=name, lean_replay=checked.stdout.strip())


def run_scenario(name, image, platform, replay):
    capture = []
    with TemporaryDirectory(prefix="redis-clocked-watch-") as directory:
        flags = ["--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
                 "--dir", "/probe", "--save", "", "--appendonly", "no", "--enable-debug-command", "local"]
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host", "--platform", platform,
            "--entrypoint", "redis-server", "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", image, *flags,
        ], text=True, timeout=90).strip()
        try:
            with ExitStack() as stack:
                clients = []
                for index, label in enumerate(("A", "B", "C")):
                    client = Client(stack.enter_context(connect(Path(directory) / "redis.sock")))
                    client.input = RecordedInput(stack.enter_context(client.input))
                    client.name = label
                    client.index = index
                    client.capture = capture
                    clients.append(client)
                info = bytes(clients[2].request(b"INFO", b"server")["bulk"]).splitlines()
                assert {b"redis_version:8.12.0", b"redis_mode:standalone", b"arch_bits:64"} <= set(info)
                emit(scenario=name)
                SCENARIOS[name](*clients)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True,
                           stdout=subprocess.DEVNULL, timeout=10)
    if replay and name not in ("passive", "active_eventually"):
        compare_lean(name, capture)
    emit(scenario=name, result="passed", requests=len(capture))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scenario", nargs="?", choices=SCENARIOS)
    parser.add_argument("--replay", action="store_true", help="check clock-independent captures with Lean")
    args = parser.parse_args()
    selected = args.scenario
    ref = json.loads((C1 / "reference.json").read_text())
    image = ref["runtime"]["image"]
    platform = ref["runtime"]["platform"]
    assert ref["release"] == "8.12.0" and platform == "linux/amd64"
    assert image.endswith("@sha256:29f0fcb48d8fe958e80767ca3f92d30aae798f940f257764620be3eec1b2fce5")
    identity = subprocess.check_output(["docker", "image", "inspect", image, "--format",
                                        "{{.Id}} {{.Os}}/{{.Architecture}}"], text=True).strip()
    emit(release=ref["release"], source=ref["server"], image=image, image_id=identity, network="host")
    for name in [selected] if selected else SCENARIOS:
        run_scenario(name, image, platform, args.replay)


if __name__ == "__main__":
    main()
