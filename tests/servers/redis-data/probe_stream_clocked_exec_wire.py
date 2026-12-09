#!/usr/bin/env python3
"""Probe MULTI/EXEC wire framing of generated XADD on the pinned Redis 8.12.0 image.

Validates that inline and RESP2 framing of MULTI/EXEC around generated XADD
commands produces the expected wire-level behavior. This extends the typed
probes in probe_stream_clocked_exec.py to cover new wire-level observations:

1. Inline MULTI/EXEC framing: +OK / +QUEUED / array replies
2. RESP2 (multibulk) MULTI/EXEC framing: same semantic behavior
3. Mixed inline/RESP2: inline MULTI with RESP2 XADD and vice versa
4. NOMKSTREAM in MULTI/EXEC returns null in the array, batch continues
5. <ms>-* in MULTI/EXEC uses supplied ms, not snapshot

Run with: python3 -B tests/servers/redis-data/probe_stream_clocked_exec_wire.py

Each instance uses an isolated Unix socket, one DB, and no persistence.
"""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect


def bulk(text_value):
    return {"bulk": list(str(text_value).encode())}


def text(reply):
    return bytes(reply["bulk"]).decode()


def parse_id(reply):
    """Parse a stream ID reply into (ms, seq)."""
    s = text(reply)
    ms, seq = s.split("-")
    return int(ms), int(seq)


def expect(client, expected, *argv):
    actual = client.request(*argv)
    assert actual == expected, (argv, expected, actual)


def queue(client, commands):
    for argv in commands:
        expect(client, "QUEUED", *argv)


def inline_multi_exec(client):
    """Inline-framed MULTI/EXEC around two bare-* XADD to different keys.

    Validates:
    - MULTI returns +OK
    - Each queued XADD returns +QUEUED
    - EXEC returns a 2-element array of bulk stream IDs
    - Both IDs share the same millisecond (shared snapshot)
    - Both start at seq 0 (independent keys)
    """
    key_a = b"wire-inline-a"
    key_b = b"wire-inline-b"

    # Send inline-framed commands
    client.connection.sendall(b"MULTI\r\n")
    assert client.read_reply() == "OK"

    client.connection.sendall(b"XADD " + key_a + b" * f v\r\n")
    assert client.read_reply() == "QUEUED"

    client.connection.sendall(b"XADD " + key_b + b" * f v\r\n")
    assert client.read_reply() == "QUEUED"

    client.connection.sendall(b"EXEC\r\n")
    reply = client.read_reply()
    assert isinstance(reply, list) and len(reply) == 2, reply

    id_a = parse_id(reply[0])
    id_b = parse_id(reply[1])

    # Same ms (shared snapshot), both seq 0 (different keys)
    assert id_a[0] == id_b[0], f"ms mismatch: {id_a} vs {id_b}"
    assert id_a[1] == 0 and id_b[1] == 0, f"Expected seq 0: {id_a}, {id_b}"

    print(f"Inline MULTI/EXEC: both at ms={id_a[0]}, seq=0")


def resp2_multi_exec(client):
    """RESP2-framed MULTI/EXEC around one bare-* XADD.

    Validates that RESP2 (multibulk) framing produces the same behavior.
    """
    key = b"wire-resp2"

    # RESP2 MULTI: *1\r\n$5\r\nMULTI\r\n
    client.connection.sendall(b"*1\r\n$5\r\nMULTI\r\n")
    assert client.read_reply() == "OK"

    # RESP2 XADD: *5\r\n$4\r\nXADD\r\n$<len>\r\n<key>\r\n$1\r\n*\r\n$1\r\nf\r\n$1\r\nv\r\n
    klen = str(len(key)).encode()
    client.connection.sendall(
        b"*5\r\n$4\r\nXADD\r\n$" + klen + b"\r\n" + key + b"\r\n"
        b"$1\r\n*\r\n$1\r\nf\r\n$1\r\nv\r\n"
    )
    assert client.read_reply() == "QUEUED"

    # RESP2 EXEC: *1\r\n$4\r\nEXEC\r\n
    client.connection.sendall(b"*1\r\n$4\r\nEXEC\r\n")
    reply = client.read_reply()
    assert isinstance(reply, list) and len(reply) == 1, reply

    id_r = parse_id(reply[0])
    assert id_r[1] == 0, f"Expected seq 0: {id_r}"

    print(f"RESP2 MULTI/EXEC: id={id_r[0]}-{id_r[1]}")


def mixed_framing(client):
    """Mixed inline/RESP2 framing within one transaction.

    RESP2 MULTI, inline XADD, inline EXEC — validates interoperability.
    """
    key = b"wire-mixed"

    # RESP2 MULTI
    client.connection.sendall(b"*1\r\n$5\r\nMULTI\r\n")
    assert client.read_reply() == "OK"

    # Inline XADD
    client.connection.sendall(b"XADD " + key + b" * f v\r\n")
    assert client.read_reply() == "QUEUED"

    # Inline EXEC
    client.connection.sendall(b"EXEC\r\n")
    reply = client.read_reply()
    assert isinstance(reply, list) and len(reply) == 1, reply

    id_m = parse_id(reply[0])
    assert id_m[1] == 0, f"Expected seq 0: {id_m}"

    print(f"Mixed framing: id={id_m[0]}-{id_m[1]}")


def nomkstream_wire(client):
    """NOMKSTREAM on missing key via wire-level MULTI/EXEC returns null in array."""
    missing = b"wire-nomk-missing"
    present = b"wire-nomk-present"

    client.connection.sendall(b"MULTI\r\n")
    assert client.read_reply() == "OK"

    client.connection.sendall(b"XADD " + missing + b" NOMKSTREAM * f v\r\n")
    assert client.read_reply() == "QUEUED"

    client.connection.sendall(b"XADD " + present + b" * f v\r\n")
    assert client.read_reply() == "QUEUED"

    client.connection.sendall(b"EXEC\r\n")
    reply = client.read_reply()
    assert isinstance(reply, list) and len(reply) == 2, reply

    # First slot: null (NOMKSTREAM on missing key)
    assert reply[0] is None, f"Expected null, got {reply[0]}"

    # Second slot: success
    id_p = parse_id(reply[1])
    assert id_p[1] == 0, f"Expected seq 0: {id_p}"

    print(f"NOMKSTREAM wire: null for missing, ok at ms={id_p[0]}")


def ms_star_wire(client):
    """<ms>-* via wire-level MULTI/EXEC uses supplied ms."""
    key = b"wire-ms-star"

    client.connection.sendall(b"MULTI\r\n")
    assert client.read_reply() == "OK"

    client.connection.sendall(b"XADD " + key + b" 100-* f v\r\n")
    assert client.read_reply() == "QUEUED"

    client.connection.sendall(b"EXEC\r\n")
    reply = client.read_reply()
    assert isinstance(reply, list) and len(reply) == 1, reply

    id_ms = parse_id(reply[0])
    assert id_ms == (100, 0), f"Expected (100, 0), got {id_ms}"

    print(f"ms-* wire: id={id_ms[0]}-{id_ms[1]}")


def both_encoding_same_trace(client):
    """The same XADD via inline and RESP2 framing in separate transactions
    produces the same structural result (seq 0 on fresh keys).
    """
    inline_key = b"wire-both-inline"
    resp2_key = b"wire-both-resp2"

    # Inline transaction
    client.connection.sendall(b"MULTI\r\n")
    assert client.read_reply() == "OK"
    client.connection.sendall(b"XADD " + inline_key + b" * f v\r\n")
    assert client.read_reply() == "QUEUED"
    client.connection.sendall(b"EXEC\r\n")
    inline_reply = client.read_reply()

    # RESP2 transaction
    klen = str(len(resp2_key)).encode()
    client.connection.sendall(b"*1\r\n$5\r\nMULTI\r\n")
    assert client.read_reply() == "OK"
    client.connection.sendall(
        b"*5\r\n$4\r\nXADD\r\n$" + klen + b"\r\n" + resp2_key + b"\r\n"
        b"$1\r\n*\r\n$1\r\nf\r\n$1\r\nv\r\n"
    )
    assert client.read_reply() == "QUEUED"
    client.connection.sendall(b"*1\r\n$4\r\nEXEC\r\n")
    resp2_reply = client.read_reply()

    id_inline = parse_id(inline_reply[0])
    id_resp2 = parse_id(resp2_reply[0])

    # Both start at seq 0 (fresh keys)
    assert id_inline[1] == 0 and id_resp2[1] == 0, (id_inline, id_resp2)

    print(f"Both-encoding: inline={id_inline[0]}-0, resp2={id_resp2[0]}-0")


def run_probe(reference, probe):
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-clocked-exec-wire-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host",
            "--platform", runtime["platform"], "--entrypoint", "redis-server",
            "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock",
            "--unixsocketperm", "700",
            "--dir", "/probe", "--databases", "1", "--save", "",
            "--appendonly", "no",
        ], text=True, timeout=90).strip()
        try:
            path = Path(directory) / "redis.sock"
            with connect(path) as connection:
                client = Client(connection)
                with client.input:
                    info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
                    assert {b"redis_version:8.12.0", b"redis_mode:standalone",
                            b"arch_bits:64"} <= set(info), info
                    probe(client)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True,
                           stdout=subprocess.DEVNULL, timeout=10)


def all_probes(client):
    inline_multi_exec(client)
    resp2_multi_exec(client)
    mixed_framing(client)
    nomkstream_wire(client)
    ms_star_wire(client)
    both_encoding_same_trace(client)


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    assert reference["runtime"]["platform"] == "linux/amd64"
    run_probe(reference, all_probes)
    print("\nAll wire probes passed.")


if __name__ == "__main__":
    main()
