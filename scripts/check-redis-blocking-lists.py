#!/usr/bin/env python3
"""Probe the C1 blocking-list scheduler boundary on pinned Redis OSS."""

from contextlib import ExitStack
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time

# Reuse the Redis data probes' RESP2 client, including its null-array decoder.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tests/servers/redis-data"))
from check import C1, Client, connect


def send(client, *argv):
    frame = [f"*{len(argv)}\r\n".encode()]
    for arg in argv:
        frame.extend((f"${len(arg)}\r\n".encode(), arg, b"\r\n"))
    client.connection.sendall(b"".join(frame))


def bulk(value):
    return {"bulk": list(value)}


def new_client(stack, path):
    connection = stack.enter_context(connect(path))
    connection.settimeout(10)
    client = Client(connection)
    stack.callback(client.input.close)
    return client


def blocked(admin, client_id, command):
    deadline = time.monotonic() + 10
    while time.monotonic() < deadline:
        reply = admin.request(b"CLIENT", b"LIST", b"ID", client_id)
        row = bytes(reply["bulk"]).split()
        fields = dict(field.split(b"=", 1) for field in row)
        if b"b" in fields.get(b"flags", b"") and fields.get(b"cmd") == command.lower():
            return
        time.sleep(0.02)
    raise AssertionError(f"client {client_id!r} did not park on {command!r}")


def park(admin, client, command, *keys):
    client_id = str(client.request(b"CLIENT", b"ID")).encode()
    send(client, command, *keys, b"0")
    blocked(admin, client_id, command)
    return client_id


def exec_pushes(client, *pushes):
    assert client.request(b"MULTI") == "OK"
    for argv in pushes:
        assert client.request(*argv) == "QUEUED"
    return client.request(b"EXEC")


def check_selection(admin, waiter):
    assert admin.request(b"RPUSH", b"immediate:b", b"y", b"z") == 2
    assert admin.request(b"LPUSH", b"immediate:a", b"x", b"w") == 2
    assert waiter.request(b"BLPOP", b"immediate:a", b"immediate:b", b"0") == [
        bulk(b"immediate:a"), bulk(b"w")]
    assert waiter.request(b"BRPOP", b"immediate:b", b"immediate:a", b"1") == [
        bulk(b"immediate:b"), bulk(b"z")]
    park(admin, waiter, b"BLPOP", b"deferred:a", b"deferred:b")
    assert admin.request(b"RPUSH", b"deferred:b", b"y") == 1
    assert admin.request(b"LPUSH", b"deferred:a", b"x") == 1
    assert waiter.read_reply() == [bulk(b"deferred:b"), bulk(b"y")]
    assert waiter.request(b"PING") == "PONG"


def check_ready_order(admin, older, newer):
    # b's queue excludes the older a-only waiter. The multi-key client retries
    # its full argv and takes a, even though b was the signal that selected it.
    a, b = b"exec-b-first:a", b"exec-b-first:b"
    older_id = park(admin, older, b"BRPOP", a)
    park(admin, newer, b"BLPOP", a, b, b)
    assert exec_pushes(admin, (b"RPUSH", b, b"y"), (b"LPUSH", a, b"x"),
                       (b"RPUSH", b, b"z")) == [1, 1, 2]
    assert newer.read_reply() == [bulk(a), bulk(b"x")]
    blocked(admin, older_id, b"BRPOP")
    assert admin.request(b"LRANGE", b, b"0", b"-1") == [bulk(b"y"), bulk(b"z")]
    assert admin.request(b"RPUSH", a, b"later") == 1
    assert older.read_reply() == [bulk(a), bulk(b"later")]
    assert newer.request(b"PING") == "PONG"

    # Reversing the creation order puts the older waiter first on a.
    a, b = b"exec-a-first:a", b"exec-a-first:b"
    park(admin, older, b"BRPOP", a)
    park(admin, newer, b"BLPOP", a, b)
    assert exec_pushes(admin, (b"LPUSH", a, b"x"), (b"RPUSH", b, b"y")) == [1, 1]
    assert older.read_reply() == [bulk(a), bulk(b"x")]
    assert newer.read_reply() == [bulk(b), bulk(b"y")]


def check_fifo(admin, first, second, third):
    key = b"fifo"
    park(admin, first, b"BLPOP", key, key)
    park(admin, second, b"BRPOP", key)
    park(admin, third, b"BLPOP", key)
    assert admin.request(b"LPUSH", key, b"a", b"b", b"c", b"d") == 4
    assert first.read_reply() == [bulk(key), bulk(b"d")]
    assert second.read_reply() == [bulk(key), bulk(b"a")]
    assert third.read_reply() == [bulk(key), bulk(b"c")]
    assert admin.request(b"LRANGE", key, b"0", b"-1") == [bulk(b"b")]


def check_timeout_and_cancel(admin, waiter):
    # Read the terminal reply with a wide socket deadline. No arrival-time race.
    a, b = b"timeout:a", b"timeout:b"
    client_id = waiter.request(b"CLIENT", b"ID")
    assert waiter.request(b"BLPOP", a, b, b"1") == {"nullArray": True}
    assert admin.request(b"EXISTS", a, b) == 0
    assert admin.request(b"CLIENT", b"UNBLOCK", str(client_id).encode(), b"ERROR") == 0
    assert admin.request(b"RPUSH", b, b"after") == 1
    assert waiter.request(b"PING") == "PONG"
    assert waiter.request(b"BRPOP", a, b, b"1") == [bulk(b), bulk(b"after")]

    a, b = b"cancel:a", b"cancel:b"
    client_id = park(admin, waiter, b"BRPOP", a, b)
    assert admin.request(b"CLIENT", b"UNBLOCK", client_id, b"ERROR") == 1
    assert waiter.read_reply() == {"error": "UNBLOCKED client unblocked via CLIENT UNBLOCK"}
    assert admin.request(b"CLIENT", b"UNBLOCK", client_id, b"ERROR") == 0
    assert exec_pushes(admin, (b"LPUSH", a, b"x"), (b"RPUSH", b, b"y")) == [1, 1]
    assert waiter.request(b"PING") == "PONG"
    assert waiter.request(b"BLPOP", a, b, b"0") == [bulk(a), bulk(b"x")]
    assert waiter.request(b"BRPOP", a, b, b"0") == [bulk(b), bulk(b"y")]


def check_exclusions(admin, waiter):
    bad, ready = b"outside:wrong-type", b"outside:ready"
    assert admin.request(b"SET", bad, b"string") == "OK"
    assert admin.request(b"RPUSH", ready, b"x") == 1
    assert waiter.request(b"BLPOP", bad, ready, b"-1") == {"error": "ERR timeout is negative"}
    assert waiter.request(b"BLPOP", bad, ready, b"0")["error"].startswith("WRONGTYPE ")
    assert waiter.request(b"BLPOP", ready, bad, b"0") == [bulk(ready), bulk(b"x")]
    assert waiter.request(b"BRPOP", b"outside:fraction", b"0.001") == {"nullArray": True}

    assert waiter.request(b"MULTI") == "OK"
    assert waiter.request(b"BLPOP", b"outside:exec-block", b"0") == "QUEUED"
    assert waiter.request(b"EXEC") == [{"nullArray": True}]


def check_server(path, reference):
    with ExitStack() as stack:
        admin, first, second, third = [new_client(stack, path) for _ in range(4)]
        info = bytes(admin.request(b"INFO", b"server")["bulk"]).splitlines()
        assert f"redis_version:{reference['release']}".encode() in info
        assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
        replication = bytes(admin.request(b"INFO", b"replication")["bulk"]).splitlines()
        assert b"role:master" in replication and b"connected_slaves:0" in replication
        check_selection(admin, first)
        check_ready_order(admin, first, second)
        check_fifo(admin, first, second, third)
        check_timeout_and_cancel(admin, first)
        check_exclusions(admin, first)


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-blocking-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host",
            "--platform", runtime["platform"], "--entrypoint", "redis-server",
            "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--databases", "1", "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            check_server(Path(directory) / "redis.sock", reference)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)
    print(f"Redis {reference['release']}: blocking list order, atomic pushes, timeout, cancellation and boundary probes passed")


if __name__ == "__main__":
    main()
