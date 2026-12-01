#!/usr/bin/env python3
"""Check Stage 1 score reads against the pinned Redis OSS image and source."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tarfile
from tempfile import TemporaryDirectory

from check import C1, Client, connect, lean_cases, score_bits
from check_wire_bitmaps import check_store


def check_source(reference, release_archive, source_archive):
    with release_archive.open("rb") as archive:
        assert hashlib.file_digest(archive, "sha256").hexdigest() == reference["server"]["full_source_sha256"]
    rows = json.loads((C1 / "inventory.json").read_text())
    assert (reference["release"], reference["server"]["commit"], reference["runtime"]["image"]) == (
        rows["release"], rows["server_commit"], rows["runtime_image"])
    paths = ("src/t_zset.c", "src/zset_btree.c", "src/zset_btree.h", "src/networking.c",
             "src/util.c", "src/object.c", "src/db.c", "src/server.c")
    with tarfile.open(release_archive) as release, tarfile.open(source_archive) as source:
        def read(path):
            pinned = source.extractfile(f"redis-{reference['server']['commit']}/{path}").read()
            assert pinned == release.extractfile(f"redis-{reference['release']}/{path}").read(), path
            return pinned

        for path in paths:
            read(path)
        inventory = {row["name"]: row for row in rows["commands"]}
        for name, arity in (("zscore", 3), ("zmscore", -3)):
            row = inventory[name]
            command = json.loads(read(row["source"]))[name.upper()]
            assert "standalone-core" in row["profiles"]
            assert (command["function"], command["arity"]) == (row["handler"], row["arity"]) == (
                name + "Command", arity)
    print(f"Redis {reference['release']} release SHA-256, {len(paths)} cited C/header files, "
          "and two registry bindings match the pinned commit", flush=True)


def seed(client, rows, encoding, negative_zero=False):
    assert client.request(b"FLUSHDB") == "OK"
    for key, value in rows:
        key = bytes(key)
        if value is None:
            continue
        if "sortedSet" in value:
            args = []
            for member, score in value["sortedSet"]:
                member = bytes(member["bulk"])
                decoded, = struct.unpack(">d", struct.pack(">Q", score["binary64"]))
                # This one external setup literal probes the sign lost by the typed domain.
                token = b"-0" if negative_zero and member == b"negZero" else repr(decoded).encode("ascii")
                args.extend((token, member))
            assert client.request(b"ZADD", key, *args) == len(args) // 2
            assert client.request(b"OBJECT", b"ENCODING", key) == {"bulk": list(encoding)}
        elif "string" in value:
            assert client.request(b"SET", key, bytes(value["string"])) == "OK"
        elif "set" in value:
            assert client.request(b"SADD", key, *(bytes(member) for member in value["set"])) == len(value["set"])
        else:
            raise AssertionError(value)
    check_store(client, rows)


def send(client, frames, count):
    client.connection.sendall(b"".join(bytes(frame) for frame in frames))
    return [client.read_reply() for _ in range(count)]


def project(actual, expected):
    """Decode only expected score positions at this finite RESP2 observation boundary."""
    if isinstance(expected, dict) and "binary64" in expected and isinstance(actual, dict) and "bulk" in actual:
        return score_bits(actual)
    if isinstance(expected, list) and isinstance(actual, list) and len(actual) == len(expected):
        return [project(got, want) for got, want in zip(actual, expected, strict=True)]
    return actual


def compare(actual, expected, context):
    logical = project(actual, expected)
    assert logical == expected, (context, actual, logical, expected)


def exec_frames(client, observer, fixture, initial):
    frames = fixture["frames"]
    assert send(client, [fixture["multi"], *frames], 1 + len(frames)) == ["OK"] + ["QUEUED"] * len(frames)
    check_store(observer, initial)
    replies, = send(client, [fixture["exec"]], 1)
    return replies


def check_mixed(client, observer, choices, encoding):
    fixture = choices[0]
    frames = fixture["frames"]
    initial = fixture["stores"][0]
    seed(client, initial, encoding)
    for index, frame in enumerate(frames):
        reply, = send(client, [frame], 1)
        matching = [case for case in choices if project(reply, case["replies"][index]) == case["replies"][index]]
        assert matching, (encoding, index, reply)
        assert all(case["stores"][index + 1] == matching[0]["stores"][index + 1] for case in matching)
        check_store(observer, matching[0]["stores"][index + 1])

    for mode in ("pipeline", "EXEC"):
        seed(client, initial, encoding)
        replies = (send(client, frames, len(frames)) if mode == "pipeline"
                   else exec_frames(client, observer, fixture, initial))
        matching = [case for case in choices if project(replies, case["replies"]) == case["replies"]]
        assert len(matching) == 1, (encoding, mode, replies)
        check_store(observer, matching[0]["stores"][-1])
    print(f"{encoding.decode()} mixed inline/RESP2: {len(frames)} sequential replies and full stores, "
          f"{len(frames)} pipelined and {len(frames)} EXEC replies with correlated full stores", flush=True)


def check_boundaries(client, observer, fixture, encoding):
    frames, expected, store = (fixture[field] for field in ("frames", "replies", "store"))
    seed(client, store, encoding, negative_zero=True)
    key = bytes(store[0][0])
    zero = b"0" if encoding == b"listpack" else b"-0"
    neg_zero = {"bulk": list(zero)}
    pos_zero = {"bulk": [48]}
    assert client.request(b"ZSCORE", key, b"negZero") == neg_zero
    assert client.request(b"ZMSCORE", key, b"negZero", b"", b"negZero") == [neg_zero, pos_zero, neg_zero]

    for index, (frame, want) in enumerate(zip(frames, expected, strict=True)):
        compare(send(client, [frame], 1), [want], (fixture["encoding"], index))
        check_store(observer, store)
    compare(send(client, frames, len(frames)), expected, "boundary pipeline")
    check_store(observer, store)
    compare(exec_frames(client, observer, fixture, store), expected, "boundary EXEC")
    check_store(observer, store)

    rejected = fixture["rejected"]
    arities = {
        "single-keyless": "zscore", "single-memberless": "zscore", "single-extra": "zscore",
        "multiple-keyless": "zmscore", "multiple-memberless": "zmscore",
    }
    assert set(rejected) == {*arities, "single-suffix", "multiple-suffix", "zcount", "zadd"}
    for label, name in arities.items():
        error = {"error": f"ERR wrong number of arguments for '{name}' command"}
        compare(send(client, [rejected[label], frames[0]], 2), [error, expected[0]], label)
    # The command table hashes full bytes but compares C strings. Both outcomes
    # are compatible with the fixture; the Lean decoder excludes these names.
    for label, want in (("single-suffix", {"binary64": 0}), ("multiple-suffix", [{"binary64": 0}])):
        first, following = send(client, [rejected[label], frames[0]], 2)
        if not (isinstance(first, dict) and first.get("error", "").startswith("ERR unknown command ")):
            compare(first, want, label)
        compare(following, expected[0], label)
    check_store(observer, store)
    print(f"{encoding.decode()} / {fixture['encoding']}: {len(frames)} sequential, pipeline and EXEC "
          f"score replies with full stores, {len(arities)} arity and 2 name suffix pipelines, "
          f"raw negative zero {zero!r}", flush=True)


def probe(runtime, fixture, encoding, listpack_limit, release):
    with TemporaryDirectory(prefix="redis-wire-sorted-scores-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host", "--platform", runtime["platform"],
            "--entrypoint", "redis-server", "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--save", "", "--appendonly", "no", "--proto-max-bulk-len", "1048576",
            "--hll-sparse-max-bytes", "3000", "--bitmap-default-roaring", "no",
            "--zset-max-listpack-entries", str(listpack_limit),
        ], text=True).strip()
        try:
            path = Path(directory) / "redis.sock"
            with connect(path) as writer, connect(path) as reader:
                client, observer = Client(writer), Client(reader)
                with client.input, observer.input:
                    info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
                    assert f"redis_version:{release}".encode() in info
                    assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
                    for name, value in ((b"proto-max-bulk-len", b"1048576"),
                                        (b"zset-max-listpack-entries", str(listpack_limit).encode())):
                        assert client.request(b"CONFIG", b"GET", name) == [
                            {"bulk": list(name)}, {"bulk": list(value)}]
                    check_mixed(client, observer, fixture["mixed"], encoding)
                    for boundary in fixture["boundaries"]:
                        check_boundaries(client, observer, boundary, encoding)
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release-archive", type=Path, required=True)
    parser.add_argument("--source-archive", type=Path, required=True)
    args = parser.parse_args()
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0" and reference["runtime"]["platform"] == "linux/amd64"
    check_source(reference, args.release_archive, args.source_archive)
    fixture, = lean_cases("WireSortedScoresDifferential.lean")
    for encoding, limit in ((b"listpack", 128), (b"btree", 0)):
        probe(reference["runtime"], fixture, encoding, limit, reference["release"])


if __name__ == "__main__":
    main()
