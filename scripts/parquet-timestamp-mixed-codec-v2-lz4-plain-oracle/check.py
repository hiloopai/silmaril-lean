"""Compare selected mixed V2 PLAIN TIMESTAMP groups with original producer files."""

from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path
import platform
import runpy
import subprocess
from tempfile import TemporaryDirectory
import zlib

import pyarrow as pa
import pyarrow.parquet as pq
from thrift.Thrift import TType


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MIXED = runpy.run_path(str(HERE.parent / "parquet-timestamp-mixed-codec-v2-oracle/check.py"))
PLAIN = runpy.run_path(str(HERE.parent / "parquet-timestamp-lz4-raw-oracle/check.py"))
DICTIONARY = runpy.run_path(str(HERE.parent / "parquet-timestamp-lz4-dictionary-v2-oracle/check.py"))
REQUIRED = runpy.run_path(str(HERE.parent / "parquet-timestamp-required-lz4-dictionary-v2-oracle/check.py"))
THRIFT, FRAMES, CRC, READ, VERIFY_IPC = (
    MIXED[key] for key in ("THRIFT", "selected_frames", "CRC", "READ_GROUP", "VERIFY_IPC"))
SCALAR, LZ4, EDIT = (PLAIN[key] for key in ("SCALAR", "LZ4", "EDIT"))
ASSEMBLE = MIXED["GZIP"]["assemble"]
PRODUCE = SCALAR["produce"]
MIN, MAX = -(2**63), 2**63 - 1


def populations(nullable):
    first = [19, None if nullable else -5, MIN, MAX]
    last = [-0x12345678ABCDEF03, 1, None if nullable else -3]
    literal = [0x12345678ABCDEF03, -0x112233445566778]
    if nullable:
        literal.insert(1, None)
    compressed = [MIN, MAX, -1, 0] + ([7, 7, None, 7] * 95 if nullable else [7] * 380)
    dictionary = (DICTIONARY["LITERAL"] if nullable else REQUIRED["ROWS"])[0]
    return [first, last], [literal, compressed], [dictionary]


def check_assembly(wire, field, parts, expected):
    parquet = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
    assert parquet.schema_arrow.field(1).equals(field) and parquet.num_row_groups == len(parts)
    for group, ((source, original), ticks, codec) in enumerate(zip(parts, expected, (0, 7, 7, 7, 0), strict=True)):
        for column in range(2):
            meta, frames = FRAMES(wire, group, column)
            source_meta, before = FRAMES(source, original, column)
            assert (meta[4], meta[5]) == (source_meta[4], source_meta[5])
            for (pos, header, body, stored), (old_pos, old_header, old_body, old_stored) in zip(frames, before, strict=True):
                assert (header, body - pos, stored) == (old_header, old_body - old_pos, old_stored)
            if column == 1:
                assert meta[4][1] == codec and meta[5][1] == len(ticks)
                assert (11 in meta) == (group == 3)
                assert frames[int(group == 3)][0] == meta[9][1]
                assert all(zlib.crc32(data) == h[4][1] % 2**32 for _, h, _, data in frames)
        assert READ(parquet, group) == ticks
        print(f"group {group}: original codec {codec}, dictionary={group == 3}, rows={len(ticks)}")


def cases(lib):
    producers, wires, outputs, origins = {}, {}, {}, {}
    for label, field in (
        ("nullable", pa.field("ticks", pa.timestamp("ns", "UTC"))),
        ("required", pa.field("ticks", pa.timestamp("us"), nullable=False)),
    ):
        zero_rows, plain_rows, dictionary_rows = populations(field.nullable)
        zero = PRODUCE(field, zero_rows, "2.0", "NONE", checksum=True, encoding="PLAIN")
        plain = PRODUCE(field, plain_rows, "2.0", "LZ4", checksum=True, encoding="PLAIN")
        dictionary = DICTIONARY["V1"]["produce"](field, dictionary_rows, page="2.0", fallback=True)
        producers.update({f"zero_{label}": zero, f"plain_{label}": plain, f"dictionary_{label}": dictionary})
        SCALAR["inspect"](zero, field, zero_rows, [{0}, {0}])
        captured = PLAIN["inspect"](plain, field, plain_rows, lib)
        assert len(captured[0]) == 1 and not EDIT["resolved"](captured[0][0][1])
        assert len(captured[1]) == 3 and all(EDIT["resolved"](frame[1]) for frame in captured[1])
        DICTIONARY["inspect"](dictionary, field, dictionary_rows, [[(8, False), (0, True), (0, True)]], lib)

        parts = [(zero, 0), (plain, 0), (plain, 1), (dictionary, 0), (zero, 1)]
        name = f"assembled_{label}"
        wires[name] = ASSEMBLE(parts)
        expected = [zero_rows[0], *plain_rows, *dictionary_rows, zero_rows[1]]
        outputs[name] = field, expected, [0, 7, 7, 7, 0]
        origins[name] = parts
        print(f"{name}, nullable={field.nullable}")
        check_assembly(wires[name], field, parts, expected)

    good = wires["assembled_required"]
    field, rows, _ = outputs["assembled_required"]
    parts = origins["assembled_required"]
    _, plain_frames = FRAMES(good, 2)
    _, _, _, raw = plain_frames[1]
    expanded = plain_frames[1][1][2][1]
    assert LZ4["reference_decode"](lib, raw + b"\x00", expanded) is None
    wires["mutated_required_crc"], crc_evidence = CRC(good, plain_frames[1])
    damaged_later, _ = CRC(good, plain_frames[2])
    wires["mutated_competing_crc"], _ = CRC(damaged_later, plain_frames[1])
    for label in ("mutated_required_crc", "mutated_competing_crc"):
        MIXED["assert_bad_crc"](wires[label], 2, rows)

    native, group = parts[2]
    def replace(label, edit):
        changed = EDIT["replace_page"](native, (group, 1, 1), edit)
        rebuilt = ASSEMBLE(parts[:2] + [(changed, group)] + parts[3:])
        wires[label] = rebuilt
        for earlier in (0, 1):
            assert FRAMES(rebuilt, earlier) == FRAMES(good, earlier)
        return FRAMES(rebuilt, 2)[1][1][0]

    tail = replace("mutated_raw_tail", lambda header, body: EDIT["encode"](header, body + b"\x00"))
    framing = replace("mutated_negative_size", lambda header, body:
        EDIT["encode"](header | {2: (TType.I32, -1)}, body))

    v1 = PRODUCE(field, rows[1:2], "1.0", "LZ4", checksum=True, encoding="PLAIN")
    delta = PRODUCE(field, rows[1:2], "2.0", "LZ4", checksum=True, encoding="DELTA_BINARY_PACKED")
    producers.update({"lz4_v1_control": v1, "lz4_delta_control": delta})
    wires["assembled_late_v1"] = ASSEMBLE(parts[:1] + [(v1, 0)])
    wires["assembled_late_delta"] = ASSEMBLE(parts[:1] + [(delta, 0)])
    v1_offset, v1_header, _, _ = FRAMES(wires["assembled_late_v1"], 1)[1][0]
    assert v1_header[1][1] == 0
    assert FRAMES(wires["assembled_late_delta"], 1)[1][0][1][8][1][4][1] == 5
    for label in ("assembled_late_v1", "assembled_late_delta"):
        native = pq.ParquetFile(pa.BufferReader(wires[label]), page_checksum_verification=True)
        assert [READ(native, g) for g in (0, 1)] == rows[:2]

    literal_offset, literal_header, _, _ = FRAMES(good, 1)[1][0]
    dictionary_offset = FRAMES(good, 3)[1][0][0]
    # This source exercises the same dictionary path with the scalar opt-in disabled.
    wires["assembled_predecessor"] = ASSEMBLE([parts[0], parts[3], parts[4]])
    return producers, wires, outputs, [
        *crc_evidence, tail, framing, v1_offset, literal_offset, literal_header[2][1], dictionary_offset]


def manifest(producers, wires):
    return {key: {name: sha256(wire).hexdigest() for name, wire in files.items()}
            for key, files in (("producers", producers), ("assemblies_and_controls", wires))}


def main():
    assert platform.python_implementation() == "CPython" and platform.python_version() == "3.13.5"
    assert pa.__version__ == "26.0.1" and version("thrift") == "0.25.0"
    with TemporaryDirectory(prefix="parquet-timestamp-mixed-lz4-plain-") as scratch:
        directory = Path(scratch)
        producers, wires, outputs, evidence = cases(LZ4["build_reference"](directory))
        assert manifest(producers, wires) == json.loads((HERE / "fixtures.json").read_text())
        for name, wire in (producers | wires).items():
            (directory / f"{name}.parquet").write_bytes(wire)
        for name, (_, rows, codecs) in outputs.items():
            (directory / f"{name}.rows").write_text("\n".join(
                str(codec) + "," + ",".join("null" if tick is None else str(tick) for tick in group)
                for codec, group in zip(codecs, rows, strict=True)))
        subprocess.run([ROOT / ".lake/build/bin/parquet-timestamp-mixed-lz4-plain-regression",
                        directory, *map(str, evidence)], cwd=ROOT, check=True)
        assert {path.stem for path in directory.glob("*.arrows")} == set(outputs)
        for name, (field, rows, _) in outputs.items():
            VERIFY_IPC((directory / f"{name}.arrows").read_bytes(), field, rows)


if __name__ == "__main__":
    main()
