#!/usr/bin/env python3
"""Probe shared-snapshot EXEC on the pinned Redis 8.12.0 image.

Validates that all queued XADD commands inside MULTI/EXEC share the same
commandTimeSnapshot(), producing deterministic outcomes without requiring
wall-clock scheduling delays or sleeps as proof.

Run with: python3 -B tests/servers/redis-data/probe_stream_clocked_exec.py

Each instance uses an isolated Unix socket, one DB, and no persistence.
"""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect


def bulk(text):
    return {"bulk": list(str(text).encode())}


def text(reply):
    return bytes(reply["bulk"]).decode()


def server_ms(client):
    seconds, micros = (int(text(part)) for part in client.request(b"TIME"))
    return seconds * 1000 + micros // 1000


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


def shared_snapshot_bare_auto(client):
    """Multiple bare-* XADD to the same fresh stream in one EXEC.

    All slots share the same commandTimeSnapshot(), so:
    - All generated IDs share the same millisecond
    - Sequence numbers are consecutive starting from 0

    This is verified without wall-clock sleeps: we bracket with TIME
    to bound the snapshot, and check structural properties of the IDs.
    """
    key = b"exec-bare-auto"
    n = 5
    expect(client, "OK", b"MULTI")
    queue(client, [
        (b"TIME",),
        *((b"XADD", key, b"*", b"i", str(i).encode()) for i in range(n)),
        (b"TIME",),
    ])
    reply = client.request(b"EXEC")
    assert isinstance(reply, list) and len(reply) == n + 2, reply

    before = reply[0]
    before_ms = int(text(before[0])) * 1000 + int(text(before[1])) // 1000
    after = reply[-1]
    after_ms = int(text(after[0])) * 1000 + int(text(after[1])) // 1000

    ids = [parse_id(reply[i + 1]) for i in range(n)]

    # All IDs share the same millisecond (the shared snapshot)
    ms_values = set(ms for ms, _ in ids)
    assert len(ms_values) == 1, f"Expected one ms value, got {ms_values}"
    shared_ms = ms_values.pop()

    # Sequences are consecutive starting from 0
    seqs = [seq for _, seq in ids]
    assert seqs == list(range(n)), f"Expected consecutive seqs, got {seqs}"

    # The shared millisecond is bounded by the TIME readings
    # (which are themselves within the EXEC snapshot due to nesting)
    assert before_ms <= shared_ms <= after_ms, (before_ms, shared_ms, after_ms)

    print(f"Shared snapshot bare-*: {n} IDs at ms={shared_ms}, seqs={seqs}")


def shared_snapshot_two_keys(client):
    """Bare-* XADD to two different fresh keys in one EXEC.

    Both keys should start their stream at (now, 0), with the same
    millisecond, proving the shared snapshot directly.
    """
    key_a = b"exec-two-a"
    key_b = b"exec-two-b"
    expect(client, "OK", b"MULTI")
    queue(client, [
        (b"XADD", key_a, b"*", b"f", b"v"),
        (b"XADD", key_b, b"*", b"f", b"v"),
    ])
    reply = client.request(b"EXEC")
    assert isinstance(reply, list) and len(reply) == 2, reply

    id_a = parse_id(reply[0])
    id_b = parse_id(reply[1])

    # Same millisecond (shared snapshot)
    assert id_a[0] == id_b[0], f"ms mismatch: {id_a} vs {id_b}"
    # Both start at seq 0 (independent keys)
    assert id_a[1] == 0 and id_b[1] == 0, f"Expected seq 0: {id_a}, {id_b}"

    print(f"Two keys: both at ms={id_a[0]}, seq=0")


def inner_error_continues(client):
    """An inner WRONGTYPE error preserves the slot reply and continues.

    Set up a string key, then EXEC: XADD on string (error), XADD on fresh key (ok).
    """
    err_key = b"exec-err-key"
    ok_key = b"exec-ok-key"
    expect(client, "OK", b"SET", err_key, b"not-a-stream")

    expect(client, "OK", b"MULTI")
    queue(client, [
        (b"XADD", err_key, b"*", b"f", b"v"),
        (b"XADD", ok_key, b"*", b"f", b"v"),
    ])
    reply = client.request(b"EXEC")
    assert isinstance(reply, list) and len(reply) == 2, reply

    # First slot: WRONGTYPE error
    assert isinstance(reply[0], dict) and "error" in reply[0], reply[0]
    assert "WRONGTYPE" in reply[0]["error"], reply[0]

    # Second slot: success
    id_ok = parse_id(reply[1])
    assert id_ok[1] == 0, f"Expected seq 0: {id_ok}"

    # The string key survives
    expect(client, bulk("not-a-stream"), b"GET", err_key)

    print(f"Inner error continues: WRONGTYPE preserved, ok at ms={id_ok[0]}")


def nomkstream_in_exec(client):
    """NOMKSTREAM on a missing key inside EXEC returns null but continues."""
    missing = b"exec-nomk-missing"
    present = b"exec-nomk-present"

    expect(client, "OK", b"MULTI")
    queue(client, [
        (b"XADD", missing, b"NOMKSTREAM", b"*", b"f", b"v"),
        (b"XADD", present, b"*", b"f", b"v"),
    ])
    reply = client.request(b"EXEC")
    assert isinstance(reply, list) and len(reply) == 2, reply

    # First slot: null (NOMKSTREAM on missing key)
    assert reply[0] is None, f"Expected null, got {reply[0]}"

    # Second slot: success
    id_present = parse_id(reply[1])
    assert id_present[1] == 0, f"Expected seq 0: {id_present}"

    # Missing key remains absent
    assert client.request(b"EXISTS", missing) == 0

    print(f"NOMKSTREAM in EXEC: null for missing, ok at ms={id_present[0]}")


def ms_star_in_exec(client):
    """<ms>-* inside EXEC uses the supplied ms, not the snapshot."""
    key = b"exec-ms-star"

    # Use a far-future ms value to seed the stream past the current time
    future_ms = 99999999999999  # ~3170 years from now

    expect(client, "OK", b"MULTI")
    queue(client, [
        (b"XADD", key, f"{future_ms}-*".encode(), b"f", b"v"),
        (b"XADD", key, f"{future_ms}-*".encode(), b"f", b"v"),
        (b"XADD", key, b"*", b"f", b"v"),
    ])
    reply = client.request(b"EXEC")
    assert isinstance(reply, list) and len(reply) == 3, reply

    id1 = parse_id(reply[0])
    id2 = parse_id(reply[1])
    id3 = parse_id(reply[2])

    assert id1 == (future_ms, 0), f"Expected ({future_ms}, 0), got {id1}"
    assert id2 == (future_ms, 1), f"Expected ({future_ms}, 1), got {id2}"
    # bare-* after far-future ms-*: compensation via successor (snapshot < last.ms)
    assert id3 == (future_ms, 2), f"Expected ({future_ms}, 2), got {id3}"

    print(f"ms-* in EXEC: {id1}, {id2}, {id3}")


def deterministic_replay(client):
    """The same EXEC batch is deterministic: running it twice on independent
    keys produces the same structural pattern (same seqs, same ms within each).
    """
    for trial in range(3):
        key = f"exec-det-{trial}".encode()
        expect(client, "OK", b"MULTI")
        queue(client, [
            (b"XADD", key, b"*", b"f", b"1"),
            (b"XADD", key, b"*", b"f", b"2"),
            (b"XADD", key, b"*", b"f", b"3"),
        ])
        reply = client.request(b"EXEC")
        ids = [parse_id(reply[i]) for i in range(3)]
        ms_values = set(ms for ms, _ in ids)
        seqs = [seq for _, seq in ids]
        assert len(ms_values) == 1, f"Trial {trial}: {ms_values}"
        assert seqs == [0, 1, 2], f"Trial {trial}: {seqs}"

    print(f"Deterministic replay: 3 trials, all consistent")


def run_probe(reference, probe):
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-clocked-exec-xadd-") as directory:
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
    shared_snapshot_bare_auto(client)
    shared_snapshot_two_keys(client)
    inner_error_continues(client)
    nomkstream_in_exec(client)
    ms_star_in_exec(client)
    deterministic_replay(client)


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    assert reference["runtime"]["platform"] == "linux/amd64"
    run_probe(reference, all_probes)
    print("\nAll probes passed.")


if __name__ == "__main__":
    main()
