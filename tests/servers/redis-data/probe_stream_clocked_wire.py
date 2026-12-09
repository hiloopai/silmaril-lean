#!/usr/bin/env python3
"""Probe the clocked generated wire profile against the pinned Redis image.

These checks are empirical. They exercise the forms admitted by
ClockedGenerated.decodeArgs: XADD key [NOMKSTREAM] (* | <ms>-*) field value ...

The probe validates:
- Bare * and <ms>-* produce expected IDs
- NOMKSTREAM on missing key returns null bulk
- Clock sensitivity: different command times yield different IDs
- Behind-retained compensation: successor rule when behind
- Explicit IDs are outside this profile (not tested here; see probe_stream_generated_ids.py)
- Wrong type produces an error
- Exhaustion at ID.max

The server clock cannot be set, so clock regression is exercised by stream IDs
whose milliseconds part is far in the future.
"""

import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect


MAX = 2**64 - 1
FUTURE = 99999999999999
WRONG_TYPE = {"error": "WRONGTYPE Operation against a key holding the wrong kind of value"}
EXHAUSTED = {"error": "ERR The stream has exhausted the last possible ID, unable to add more items"}
SMALLER = {"error": "ERR The ID specified in XADD is equal or smaller than the target stream top item"}


def b(value):
    return value if isinstance(value, bytes) else str(value).encode()


def bulk(text):
    return {"bulk": list(b(text))}


def text(reply):
    return bytes(reply["bulk"]).decode()


def server_ms(client):
    seconds, micros = (int(text(part)) for part in client.request(b"TIME"))
    return seconds * 1000 + micros // 1000


def xadd(client, key, *options, id_="*"):
    return client.request(b"XADD", key, *map(b, options), b(id_), b"f", b"v")


def bare_auto(client):
    """Bare * on fresh key: ID ms is bracketed by server time, seq is 0."""
    lo = server_ms(client)
    reply = xadd(client, b"ba-auto")
    hi = server_ms(client)
    ms, seq = map(int, text(reply).split("-"))
    assert lo <= ms <= hi and seq == 0, (lo, reply, hi)


def bare_ms(client):
    """Bare <ms>-* on fresh key."""
    assert xadd(client, b"ba-ms5", id_="5-*") == bulk("5-0")
    assert xadd(client, b"ba-ms0", id_="0-*") == bulk("0-1")


def nomkstream_missing(client):
    """NOMKSTREAM on missing key: null bulk for both auto and ms-*."""
    assert xadd(client, b"nmk-null", "NOMKSTREAM") is None
    assert xadd(client, b"nmk-null", "NOMKSTREAM", id_="5-*") is None
    assert client.request(b"EXISTS", b"nmk-null") == 0


def nomkstream_existing(client):
    """NOMKSTREAM on existing key: appends normally."""
    assert xadd(client, b"nmk-exist", id_=f"{FUTURE}-5") == bulk(f"{FUTURE}-5")
    result = xadd(client, b"nmk-exist", "NOMKSTREAM")
    assert result == bulk(f"{FUTURE}-6"), result
    result = xadd(client, b"nmk-exist", "NOMKSTREAM", id_=f"{FUTURE}-*")
    assert result == bulk(f"{FUTURE}-7"), result


def clock_sensitivity(client):
    """Different command times on the same key produce different auto IDs."""
    lo = server_ms(client)
    r1 = xadd(client, b"cs-time")
    r2 = xadd(client, b"cs-time")
    hi = server_ms(client)
    ms1, seq1 = map(int, text(r1).split("-"))
    ms2, seq2 = map(int, text(r2).split("-"))
    assert lo <= ms1 <= hi and lo <= ms2 <= hi, (lo, r1, r2, hi)
    # Either ms advanced (different IDs) or same ms with successor seq
    assert (ms1, seq1) < (ms2, seq2), (r1, r2)


def compensation(client):
    """Clock behind last-generated: successor rule."""
    assert xadd(client, b"comp", id_=f"{FUTURE}-5") == bulk(f"{FUTURE}-5")
    # bare * when clock is behind: successor
    result = xadd(client, b"comp")
    assert result == bulk(f"{FUTURE}-6"), result
    # ms-* when ms is behind: SMALLER error
    result = xadd(client, b"comp", id_=f"{FUTURE - 1}-*")
    assert result == SMALLER, result
    # ms-* when ms is equal: successor
    result = xadd(client, b"comp", id_=f"{FUTURE}-*")
    assert result == bulk(f"{FUTURE}-7"), result


def wrong_type(client):
    """XADD on a string key produces WRONGTYPE."""
    assert client.request(b"SET", b"cw-str", b"x") == "OK"
    assert xadd(client, b"cw-str") == WRONG_TYPE
    assert xadd(client, b"cw-str", id_="5-*") == WRONG_TYPE
    assert xadd(client, b"cw-str", "NOMKSTREAM") == WRONG_TYPE


def exhaustion(client):
    """At max ID, both * and ms-* produce exhaustion."""
    assert xadd(client, b"cw-top", id_=f"{MAX}-{MAX - 1}") == bulk(f"{MAX}-{MAX - 1}")
    assert xadd(client, b"cw-top") == bulk(f"{MAX}-{MAX}")
    for id_ in ["*", "0-*", f"{MAX}-*"]:
        result = xadd(client, b"cw-top", id_=id_)
        assert result == EXHAUSTED, (id_, result)
        result = xadd(client, b"cw-top", "NOMKSTREAM", id_=id_)
        assert result == EXHAUSTED, (id_, result)


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    runtime = reference["runtime"]
    with TemporaryDirectory(prefix="redis-stream-clocked-wire-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host", "--platform", runtime["platform"],
            "--entrypoint", "redis-server", "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            with connect(Path(directory) / "redis.sock") as connection:
                client = Client(connection)
                with client.input:
                    info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
                    assert {b"redis_version:8.12.0", b"redis_mode:standalone", b"arch_bits:64"} <= set(info)
                    for scenario in (bare_auto, bare_ms, nomkstream_missing, nomkstream_existing,
                                     clock_sensitivity, compensation, wrong_type, exhaustion):
                        scenario(client)
                        print(f"Redis 8.12.0 clocked-wire probe passed: {scenario.__name__}", flush=True)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)


if __name__ == "__main__":
    main()
