#!/usr/bin/env python3
"""Compare bounded stream frames and clean EXEC with pinned Redis OSS 8.12.0."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tarfile
from tempfile import TemporaryDirectory
import tomllib

from check import C1, Client, connect, lean_cases
from check_wire_bitmaps import check_store, compare
from check_wire_sorted_sets import match_outcome


def check_pins(reference, release_archive, source_archive):
    shard = tomllib.loads((C1 / "experimental/wire-streams.toml").read_text())
    previous = tomllib.loads((C1 / "experimental" / shard["inherits"]).read_text())
    bindings = tomllib.loads((C1 / shard["typed_family"]).read_text())
    inventory = json.loads((C1 / shard["inventory"]).read_text())
    assert shard["release"] == bindings["profile"]["release"] == inventory["release"] == reference["release"]
    assert shard["server_commit"] == bindings["pin"]["server_commit"] == inventory["server_commit"] == reference["server"]["commit"]
    assert inventory["runtime_image"] == reference["runtime"]["image"]
    assert reference["runtime"]["platform"] == "linux/amd64"
    assert shard["status"] == "experimental" and shard["upstream_refinement"] == "unproved"

    registry = {row["name"]: row for row in inventory["commands"] if row["family"] == "stream"}
    typed = {row["inventory_entry"]: row for row in bindings["forms"]}
    forms, counts = shard["forms"], shard["counts"]
    assert typed.keys() == {"xadd", "xlen", "xdel", "xrange", "xrevrange"}
    assert forms.keys() == typed.keys() | {"xtrim"}
    paths = bindings["source_sha256"] | shard["source_sha256"]
    add = forms["xadd"]
    landed_add = check_trim_bindings(shard, add, paths)
    assert add["shapes"] == [
        "XADD key ms-seq field value [field value ...]",
        *landed_add,
        "XADD key NOMKSTREAM <ms>-<seq> field value [field value ...]",
        *(post_trim_no_mkstream(shape) for shape in landed_add if " NOMKSTREAM " in shape),
    ]
    assert forms["xtrim"]["shapes"] == check_trim_bindings(shard, forms["xtrim"], paths)
    assert counts["added_typed_commands"] == counts["added_frame_encodings"] == 0
    assert counts["first_byte_routes"] == counts["added_mixed_names"] == len(forms)
    assert counts["added_argv_shapes"] == sum(len(form["shapes"]) for form in forms.values())
    for count in ("mixed_unbatched_names", "mixed_clean_exec_names_with_controls"):
        assert counts[count] == previous["counts"][count] + len(forms)
    for name, form in forms.items():
        row = registry[name]
        if name in typed:
            assert row["source"] in typed[name]["redis_source"]
        assert bindings["profile"]["inventory_profile"] in row["profiles"]
        assert (form["handler"], form["registry_arity"]) == (row["handler"], row["arity"])

    if release_archive is not None:
        with release_archive.open("rb") as archive:
            assert hashlib.file_digest(archive, "sha256").hexdigest() == reference["server"]["full_source_sha256"]
        with tarfile.open(release_archive) as release, tarfile.open(source_archive) as source:
            prefix = f"redis-{shard['server_commit']}/"
            for path, digest in paths.items():
                pinned = source.extractfile(prefix + path).read()
                assert hashlib.sha256(pinned).hexdigest() == digest, path
                assert release.extractfile(f"redis-{shard['release']}/{path}").read() == pinned, path
            for name, form in forms.items():
                command = json.load(source.extractfile(prefix + registry[name]["source"]))[name.upper()]
                assert (command["function"], command["arity"]) == (form["handler"], form["registry_arity"])
        print(f"Full release SHA-256 and {len(paths)} cited files match the pinned source")
    print(f"Release, commit, runtime and {len(forms)} stream registry bindings agree")
    return shard["empirical"]


def check_trim_bindings(shard, form, paths):
    shapes = []
    for path in form["typed"]:
        trim = tomllib.loads((C1 / "experimental" / path).read_text())
        assert (trim["release"], trim["commit"]) == (shard["release"], shard["server_commit"])
        for source, pin in trim["sources"].items():
            assert pin["sha256"] == paths[source]
        for shape in trim["semantics"]["forms"]:
            if " [=]" in shape:
                shapes.extend(shape.replace(" [=]", marker) for marker in ("", " ="))
            else:
                shapes.append(shape)
    return shapes


def post_trim_no_mkstream(shape):
    options, entry = shape.split(" <ms>-<seq>", 1)
    return options.replace(" NOMKSTREAM", "", 1) + " NOMKSTREAM <ms>-<seq>" + entry


def bulk(octets):
    return {"bulk": list(octets)}


def check_snapshot(client, rows, final=False):
    check_store(client, rows)
    # Project the typed stream state and independently check fixture metadata retained by Redis.
    counters = {b"stable": (1, b"0-0")}
    if final:
        counters.update({
            b"\x00\xff": (4, b"18446744073709551615-18446744073709551615"),
            b"": (11, b"1-0"),
            b"max-trim": (6, b"0-0"),
            b"min-trim": (4, b"0-0"),
        })
    streams = {bytes(key): value for key, value in rows if value is not None and "stream" in value}
    assert streams.keys() == counters.keys()
    for key, value in streams.items():
        reply = client.request(b"XINFO", b"STREAM", key, b"FULL", b"COUNT", b"0")
        info = {bytes(name["bulk"]): field for name, field in zip(reply[::2], reply[1::2], strict=True)}
        entries = value["stream"]
        added, max_deleted = counters[key]
        expected = {
            b"length": len(entries),
            b"last-generated-id": bulk(value["lastGenerated"].encode()),
            b"recorded-first-entry-id": bulk(entries[0][0].encode() if entries else b"0-0"),
            b"entries": [[bulk(entry_id.encode()), [bulk(item) for pair in fields for item in pair]]
                         for entry_id, fields in entries],
            b"entries-added": added,
            b"max-deleted-entry-id": bulk(max_deleted),
            b"groups": [],
        }
        assert {name: info[name] for name in expected} == expected, (key, info, expected)


def seed(client, rows):
    assert client.request(b"FLUSHDB") == "OK"
    for key, value in rows:
        if value is None:
            continue
        key = bytes(key)
        if "sortedSet" in value:
            args = []
            for member, score in value["sortedSet"]:
                decoded, = struct.unpack(">d", struct.pack(">Q", score["binary64"]))
                args.extend([repr(decoded).encode("ascii"), bytes(member["bulk"])])
            assert client.request(b"ZADD", key, *args) == len(args) // 2
        elif "stream" in value:
            for entry_id, fields in value["stream"]:
                args = [bytes(item) for pair in fields for item in pair]
                assert client.request(b"XADD", key, entry_id.encode(), *args) == bulk(entry_id.encode())
        elif "string" in value:
            assert client.request(b"SET", key, bytes(value["string"])) == "OK"
        elif "set" in value:
            assert client.request(b"SADD", key, *(bytes(member) for member in value["set"])) == len(value["set"])
        else:
            raise AssertionError(value)
    check_snapshot(client, rows)


def probe(path, reference, checked, node_limit, bulk_limit):
    with connect(path) as writer, connect(path) as reader:
        client, observer = Client(writer), Client(reader)
        with client.input, observer.input:
            info = bytes(client.request(b"INFO", b"server")["bulk"]).splitlines()
            assert f"redis_version:{reference['release']}".encode() in info
            assert b"redis_mode:standalone" in info and b"arch_bits:64" in info
            for name, value in [(b"bitmap-default-roaring", b"no"),
                                (b"proto-max-bulk-len", str(bulk_limit).encode()),
                                (b"stream-node-max-entries", str(node_limit).encode())]:
                assert client.request(b"CONFIG", b"GET", name) == [bulk(name), bulk(value)]

            seed(client, checked["initial"])
            client.connection.sendall(bytes(checked["plain"]))
            actual = [client.read_reply() for _ in checked["outcomes"][0]["replies"]]
            outcome_idx = next(i for i, row in enumerate(checked["outcomes"]) if row["replies"] == actual)
            check_snapshot(client, checked["outcomes"][outcome_idx]["store"], final=True)

            # Generated-aware <ms>-* replay continues from postMinEnding.
            if "generated" in checked:
                generated = checked["generated"]
                client.connection.sendall(bytes(generated["plain"]))
                gen_actual = [client.read_reply() for _ in generated["replies"]]
                for actual_reply, expected in zip(gen_actual, generated["replies"], strict=True):
                    if isinstance(expected, dict) and "error" in expected:
                        assert isinstance(actual_reply, dict) and "error" in actual_reply, (actual_reply, expected)
                        assert actual_reply["error"].startswith(expected["error"].split(" ")[0]), (actual_reply, expected)
                    elif expected is None:
                        assert actual_reply is None, (actual_reply, expected)
                    else:
                        assert actual_reply == expected, (actual_reply, expected)
                check_store(client, generated["stores"][outcome_idx])

            seed(client, checked["initial"])
            compare(client, checked["queue"])
            compare(observer, checked["before"])
            check_snapshot(observer, checked["initial"])
            client.connection.sendall(bytes(checked["exec"]))
            final = match_outcome(client.read_reply(), checked["outcomes"])
            compare(observer, checked["after"])
            check_snapshot(observer, final, final=True)

            seed(client, checked["initial"])
            for case in checked["boundary"] + checked["rejected_exec"]:
                compare(client, case)
                check_snapshot(client, checked["initial"])


def check_counts(checked, evidence):
    outcomes = checked["outcomes"]
    assert len(outcomes) == evidence["sample_pairs"] == 2
    assert outcomes[0]["replies"] != outcomes[1]["replies"] and outcomes[0]["store"] != outcomes[1]["store"]
    for outcome in outcomes:
        assert len(outcome["replies"]) == evidence["unbatched_frame_replies"] == evidence["exec_fifo_replies"]
        for store in (outcome["store"], checked["initial"]):
            assert len(store) == len({bytes(key) for key, _ in store}) == evidence["store_rows"]
        assert sum(value is not None for _, value in outcome["store"]) == evidence["final_present_keys"]
    assert len(checked["queue"]["replies"]) + 1 == evidence["exec_frame_replies"]
    assert len(checked["before"]["replies"]) + len(checked["after"]["replies"]) == evidence["observer_reads"]
    assert len(checked["boundary"]) == evidence["boundary_pipelines"]
    assert len(checked["rejected_exec"]) == evidence["excluded_transactions"]
    assert all(len(case["replies"]) == 4 for case in checked["rejected_exec"])
    if "generated" in checked:
        assert len(checked["generated"]["replies"]) == evidence["generated_operations"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release-archive", type=Path)
    parser.add_argument("--source-archive", type=Path)
    args = parser.parse_args()
    if (args.release_archive is None) != (args.source_archive is None):
        parser.error("provide both the full release archive and the pinned commit archive")

    reference = json.loads((C1 / "reference.json").read_text())
    evidence = check_pins(reference, args.release_archive, args.source_archive)
    fixtures = lean_cases("WireStreamsDifferential.lean")
    assert [checked["encoding"] for checked in fixtures] == evidence["encodings"]
    for checked in fixtures:
        check_counts(checked, evidence)

    runtime = reference["runtime"]
    bulk_limit = evidence["proto_max_bulk_len"]
    for node_limit in evidence["stream_node_max_entries"]:
        with TemporaryDirectory(prefix="redis-wire-streams-") as directory:
            container = subprocess.check_output([
                "docker", "run", "--rm", "-d", "--network", "host",
                "--platform", runtime["platform"], "--entrypoint", "redis-server",
                "--user", f"{os.getuid()}:{os.getgid()}",
                "--mount", f"type=bind,src={directory},dst=/probe", runtime["image"],
                "--port", "0", "--unixsocket", "/probe/redis.sock", "--unixsocketperm", "700",
                "--save", "", "--appendonly", "no", "--bitmap-default-roaring", "no",
                "--proto-max-bulk-len", str(bulk_limit), "--stream-node-max-entries", str(node_limit),
            ], text=True).strip()
            try:
                for checked in fixtures:
                    probe(Path(directory) / "redis.sock", reference, checked, node_limit, bulk_limit)
                    print(f"Redis {reference['release']} {checked['encoding']}-first, node limit {node_limit}: "
                          f"{evidence['unbatched_frame_replies']} unbatched, {evidence['exec_frame_replies']} transaction "
                          f"frame replies ({evidence['exec_fifo_replies']} EXEC slots), two complete final stores, "
                          f"two observer reads, {evidence['boundary_pipelines']} two-frame boundary pipelines "
                          f"and {evidence['excluded_transactions']} excluded clean-EXEC forms matched")
            finally:
                subprocess.run(["docker", "rm", "-f", container], check=True, stdout=subprocess.DEVNULL)


if __name__ == "__main__":
    main()
