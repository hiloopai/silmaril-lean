#!/usr/bin/env python3
"""Compare bounded LCS replay and clean EXEC with pinned Redis OSS 8.12.0."""

from itertools import groupby
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check import C1, Client, connect, lean_cases
from check_wire_arrays import bulk, error, send
from check_wire_bitmaps import check_store


LOW = 2**20
HIGH = 4 * 2**32
SPARSE_LIMIT = 21
WORKSPACE_ERROR = error("Insufficient memory, transient memory for LCS exceeds proto-max-bulk-len")
OPERAND_ERROR = error("value is not an integer or out of range")


def check_fixture(client, observer, fixture):
    steps = fixture["steps"]
    frames = [step["bytes"] for step in steps]
    expected = [step["reply"] for step in steps]
    final_store = steps[-1]["store"]
    encoding = fixture["encoding"]

    def compare(actual, want, context):
        for i, (reply, expected_reply) in enumerate(zip(actual, want, strict=True)):
            assert reply == expected_reply, (encoding, context, i, reply, expected_reply)

    assert client.request(b"FLUSHDB") == "OK"
    for i, step in enumerate(steps):
        compare(send(client, [step["bytes"]], 1), [step["reply"]], f"sequential step {i}")
        check_store(observer, step["store"])

    assert client.request(b"FLUSHDB") == "OK"
    compare(send(client, frames, len(frames)), expected, "pipeline")
    check_store(observer, final_store)

    assert client.request(b"FLUSHDB") == "OK"
    assert send(client, [fixture["multi"], *frames], len(frames) + 1) == ["OK"] + ["QUEUED"] * len(frames)
    assert observer.request(b"DBSIZE") == 0
    replies, = send(client, [fixture["exec"]], 1)
    compare(replies, expected, "EXEC")
    check_store(observer, final_store)

    # These excluded options have upstream results, including some successes.
    assert client.request(b"FLUSHDB") == "OK"
    empty_index = [bulk(b"matches"), [], bulk(b"len"), 0]
    arity = error("wrong number of arguments for 'lcs' command")
    excluded = {
        "keyless": arity,
        "one-key": arity,
        "missing-minimum": error("syntax error"),
        "unknown-option": error("syntax error"),
        "duplicate-index": empty_index,
        "duplicate-width": empty_index,
        "duplicate-minimum": empty_index,
        "ambiguous-mode": error("If you want both the length and indexes, please just use IDX."),
        "no-index": bulk(b""),
        "nonkeyword-suffix": error("syntax error"),
    }
    rejects = {item["label"]: item["bytes"] for item in fixture["rejected"]}
    assert set(rejects) == set(excluded) | {"suffixed-name"}
    for label, reply in excluded.items():
        assert send(client, [rejects[label], frames[0]], 2) == [reply, bulk(b"")], label
    unknown, following = send(client, [rejects["suffixed-name"], frames[0]], 2)
    # The command table hashes full SDS bytes but compares C strings.
    # A NUL-suffixed spelling can hit the same bucket as LCS.
    assert unknown == bulk(b"") or unknown.get("error", "").startswith("ERR unknown command ")
    assert following == bulk(b"")
    assert send(client, [fixture["multi"], rejects["keyless"], fixture["discard"]], 3) == ["OK", arity, "OK"]
    assert observer.request(b"DBSIZE") == 0

    if encoding == "inline":
        assert send(client, [fixture["inlineCap"], frames[0]], 2) == [0, bulk(b"")]
        assert observer.request(b"DBSIZE") == 0

    # Four bytes per cell, with the missing left operand contributing one row.
    # Both encodings run against the same pre-existing byte string.
    len_frame, invalid_minimum = fixture["workspaceFrames"]
    limits = fixture["maxBulkLen"]
    for length in (262143, 262144):
        payload = b"x" * length
        assert client.request(b"SET", b"left", payload) == "OK"
        want = 0 if 4 * (length + 1) <= limits else WORKSPACE_ERROR
        compare(send(client, [len_frame, invalid_minimum], 2), [want, OPERAND_ERROR], "workspace")
        assert send(client, [fixture["multi"], len_frame, invalid_minimum, fixture["exec"]], 4) == [
            "OK", "QUEUED", "QUEUED", [want, OPERAND_ERROR]]
        check_store(observer, [(b"left", {"string": list(payload)}), (b"missing", None)])

    print(f"{encoding}, bulk limit {limits}: {len(steps)} sequential replies and full stores, "
          f"{len(steps)} pipeline replies and full store, {len(steps)} clean EXEC slots and full store, "
          f"{len(rejects)} excluded argv boundaries, both workspace cases and operand precedence", flush=True)


def check_config(runtime, limit, fixtures):
    with TemporaryDirectory(prefix="redis-wire-lcs-") as directory:
        container = subprocess.check_output([
            "docker", "run", "--rm", "-d", "--network", "host", "--platform", runtime["platform"],
            "--entrypoint", "redis-server", "--user", f"{os.getuid()}:{os.getgid()}",
            "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
            "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
            "--bitmap-default-roaring", "no", "--proto-max-bulk-len", str(limit),
            "--hll-sparse-max-bytes", str(SPARSE_LIMIT), "--save", "", "--appendonly", "no",
        ], text=True).strip()
        try:
            socket = Path(directory) / "redis.sock"
            with connect(socket) as writer, connect(socket) as reader:
                client, observer = Client(writer), Client(reader)
                with client.input, observer.input:
                    info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
                    assert b"redis_version:8.12.0" in info
                    assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
                    for key, value in [(b"bitmap-default-roaring", b"no"),
                                       (b"proto-max-bulk-len", str(limit).encode()),
                                       (b"hll-sparse-max-bytes", str(SPARSE_LIMIT).encode())]:
                        assert client.request(b"CONFIG", b"GET", key) == [bulk(key), bulk(value)]
                    registry, = client.request(b"COMMAND", b"INFO", b"LCS")
                    assert registry[:2] == [bulk(b"lcs"), -3]
                    for fixture in fixtures:
                        check_fixture(client, observer, fixture)

            # Over-limit lengths are rejected from the header, including at the
            # upper profile setting. Exercise a complete at-limit frame at 1 MiB.
            if limit == LOW:
                with connect(socket) as writer:
                    client = Client(writer)
                    with client.input:
                        assert client.request(b"SET", b"bulk-edge", b"x" * limit) == "OK"
                        assert client.request(b"STRLEN", b"bulk-edge") == limit
            with connect(socket) as writer:
                client = Client(writer)
                with client.input:
                    assert send(client, [f"*1\r\n${limit + 1}\r\n".encode()], 1) == [
                        error("Protocol error: invalid bulk length")]
        finally:
            subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)


def main():
    reference = json.loads((C1 / "reference.json").read_text())
    assert reference["release"] == "8.12.0"
    assert reference["runtime"]["platform"] == "linux/amd64"
    fixtures = lean_cases("WireLcsDifferential.lean")
    assert [(f["maxBulkLen"], f["encoding"]) for f in fixtures] == [
        (limit, encoding) for limit in (LOW, HIGH) for encoding in ("multibulk", "inline")]
    for limit, group in groupby(fixtures, key=lambda fixture: fixture["maxBulkLen"]):
        check_config(reference["runtime"], limit, group)


if __name__ == "__main__":
    main()
