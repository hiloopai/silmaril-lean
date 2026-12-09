"""Reproduce and audit two labeled buffer substitutions in a PyArrow V5 stream."""

from hashlib import sha256, shake_256
import json
from pathlib import Path
import runpy
import struct
import subprocess
import tempfile

import pyarrow as pa

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
IPC = runpy.run_path(str(ROOT / "tests/formats/arrow-ipc/lz4-frame/fixture.py"))
LZ4 = runpy.run_path(str(ROOT / "scripts/lz4-frame-multi-oracle/check.py"))


def batches():
    tail = "".join(chr(32 + c % 95) for c in shake_256(b"arrow-ipc independent frame").digest(1024))
    return [
        pa.record_batch([pa.array([-(2**31), 0, 2**31 - 1], pa.int32()),
                         pa.array([None, "", "雪🙂"], pa.string())], names=["n", "t"]),
        pa.record_batch([pa.array([7, None], pa.int32()), pa.array(["a" * 65536 + tail, None], pa.string())],
                        names=["n", "t"]),
    ]


def emit(records, codec):
    output = pa.BufferOutputStream()
    options = pa.ipc.IpcWriteOptions(metadata_version=pa.ipc.MetadataVersion.V5, compression=codec,
                                     use_threads=False)
    with pa.ipc.new_stream(output, records[0].schema, options=options) as writer:
        for record in records:
            writer.write_batch(record)
    return output.getvalue().to_pybytes()


def bodies(wire, compressed):
    frames = list(IPC["frames"](wire, compressed))
    assert [kind for kind, _ in frames] == [3, 3]
    return [body for _, body in frames]


def buffers(wire, body):
    return [wire[body["start"] + item["offset"]:body["start"] + item["offset"] + item["length"]]
            for item in body["wires"]]


def substitute(genuine, replacements):
    """Rebuild only record bodies, buffer descriptors and Message.bodyLength."""
    cursor = 8 + struct.unpack_from("<I", genuine, 4)[0]
    output = bytearray(genuine[:cursor])
    for ordinal, body in enumerate(bodies(genuine, True)):
        metadata = bytearray(genuine[cursor + 8:body["start"]])
        message = IPC["target"](metadata, 0)
        header = IPC["table"](metadata, message, 2)
        vector = IPC["table"](metadata, header, 2)
        changed_body = bytearray()
        for index, raw in enumerate(buffers(genuine, body)):
            new = replacements.get((ordinal, index), raw)
            struct.pack_into("<qq", metadata, vector + 4 + 16 * index, len(changed_body), len(new))
            changed_body.extend(new)
            changed_body.extend(b"\0" * (-len(new) % 8))
        struct.pack_into("<q", metadata, IPC["table_field"](metadata, message, 3), len(changed_body))
        output.extend(genuine[cursor:cursor + 8])
        output.extend(metadata)
        output.extend(changed_body)
        cursor = body["start"] + body["length"]
    return bytes(output) + genuine[cursor:]


def frame_tags(frame):
    assert frame[:4] == bytes.fromhex("04224d18")
    flags = frame[4]
    cursor = 7 + (8 if flags & 8 else 0)
    tags = []
    while True:
        tag, = struct.unpack_from("<I", frame, cursor)
        cursor += 4
        if not tag:
            break
        tags.append((bool(tag >> 31), tag & 0x7FFFFFFF))
        cursor += (tag & 0x7FFFFFFF) + (4 if flags & 16 else 0)
    assert cursor + (4 if flags & 4 else 0) == len(frame)
    return tags


def audit(lib, wire, plain):
    saw_empty = saw_literal = False
    charges = []
    for actual, reference in zip(bodies(wire, True), bodies(plain, False), strict=True):
        encoded = decoded = blocks = 0
        for raw, logical in zip(buffers(wire, actual), buffers(plain, reference), strict=True):
            decoded += len(logical)
            if not raw:
                assert not logical
                saw_empty = True
            elif struct.unpack_from("<q", raw)[0] == -1:
                assert raw[8:] == logical
                saw_literal = True
            else:
                assert struct.unpack_from("<q", raw)[0] == len(logical)
                frame = raw[8:]
                assert frame[4] & 0x20
                blocks += len(frame_tags(frame))
                encoded += len(frame)
                assert LZ4["reference_decode"](lib, frame, len(logical)) == logical
        charges.append(dict(physical=actual["length"], encoded=encoded, decoded=decoded,
                            blocks=blocks, work=encoded + decoded + blocks))
    assert saw_empty and saw_literal
    return charges


def main():
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    records = batches()
    genuine, plain = emit(records, "lz4"), emit(records, None)
    genuine_data = buffers(genuine, bodies(genuine, True)[1])[4][8:]
    assert not genuine_data[4] & 0x20 and frame_tags(genuine_data) == [(False, 267), (True, 1024)]
    plain_bodies = bodies(plain, False)
    raw_ints = buffers(plain, plain_bodies[0])[1]
    raw_text = buffers(plain, plain_bodies[1])[4]
    with tempfile.TemporaryDirectory(prefix="arrow-ipc-lz4-multi-") as folder:
        work = Path(folder)
        lib = LZ4["build_reference"](work)
        frame = LZ4["produce"](lib, raw_text, True)
        assert frame[4] == 0x7C and frame_tags(frame) == [(False, 267), (True, 1024)]
        replacements = {(0, 1): struct.pack("<q", -1) + raw_ints,
                        (1, 4): struct.pack("<q", len(raw_text)) + frame}
        edited = substitute(genuine, replacements)
        for ordinal, (before, after) in enumerate(zip(bodies(genuine, True), bodies(edited, True), strict=True)):
            for index, (old, new) in enumerate(zip(buffers(genuine, before), buffers(edited, after), strict=True)):
                assert new == replacements.get((ordinal, index), old)
        charges = audit(lib, edited, plain)
        last = bodies(edited, True)[1]
        descriptor = last["wires"][4]
        end = last["start"] + descriptor["offset"] + descriptor["length"]
        bad = bytearray(edited)
        bad[end - 1] ^= 1
        wires = {"pyarrow-linked": genuine, "pyarrow-plain": plain,
                 "substituted-independent": edited, "mutated-content-checksum": bytes(bad)}
        for name, wire in wires.items():
            (work / f"{name}.arrows").write_bytes(wire)
            if name != "mutated-content-checksum":
                with pa.ipc.open_stream(wire) as reader:
                    assert reader.schema == records[0].schema
                    for actual, expected in zip(reader, records, strict=True):
                        assert actual.equals(expected)
        pins = {"sha256": {name: sha256(wire).hexdigest() for name, wire in wires.items()},
                "charges": charges}
        assert pins == json.loads((HERE / "fixtures.json").read_text()), pins
        subprocess.run([ROOT / ".lake/build/bin/arrow_ipc_metadata_tests", "--check-lz4-multi", work],
                       cwd=ROOT, check=True)
        print("PyArrow and pinned liblz4 verified exact spans, stored/real compressed blocks, and ordered rows")


if __name__ == "__main__":
    main()
