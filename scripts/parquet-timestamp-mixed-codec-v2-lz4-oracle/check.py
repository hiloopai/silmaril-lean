"""Check selected mixed-codec V2 TIMESTAMP groups against original PyArrow chunks."""

from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path
import platform
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory
import zlib

import pyarrow as pa
import pyarrow.parquet as pq
from thrift.Thrift import TType


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MIXED = runpy.run_path(str(HERE.parent / "parquet-timestamp-mixed-codec-v2-oracle/check.py"))
LZ4_V2 = runpy.run_path(str(HERE.parent / "parquet-timestamp-lz4-dictionary-v2-oracle/check.py"))
REQUIRED = runpy.run_path(str(HERE.parent / "parquet-timestamp-required-lz4-dictionary-v2-oracle/check.py"))
THRIFT, FRAMES, CRC, READ, VERIFY_IPC = (
    MIXED[key] for key in ("THRIFT", "selected_frames", "CRC", "READ_GROUP", "VERIFY_IPC"))
ASSEMBLE, LZ4, HYBRID, PRODUCE = (
    MIXED["GZIP"]["assemble"], LZ4_V2["LZ4"], LZ4_V2["SNAPPY"]["hybrid"], LZ4_V2["V1"]["produce"])


def inspect_uncompressed(wire, field, rows):
    native = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
    assert native.schema_arrow.field(1).equals(field) and native.num_row_groups == len(rows)
    for index, ticks in enumerate(rows):
        meta, (dictionary, *pages) = FRAMES(wire, index)
        assert meta[4] == (TType.I32, 0) and meta[5][1] == len(ticks)
        assert dictionary[0] == meta[11][1] and pages[0][0] == meta[9][1]
        assert all(h[2][1] == h[3][1] == len(b) and zlib.crc32(b) == h[4][1] % 2**32
                   for _, h, _, b in [dictionary, *pages])
        _, header, _, stored = dictionary
        assert header[1][1] == 2 and header[7][1][2][1] == 0
        entries = [word for word, in struct.iter_unpack("<q", stored)]
        assert len(entries) == header[7][1][1][1]
        cursor, tags = 0, []
        for _, header, _, stored in pages:
            assert header[1][1] == 3
            count, nulls, page_rows, tag, definitions, repetitions, flag = (
                header[8][1][i][1] for i in range(1, 8))
            expected = ticks[cursor:cursor + count]
            cursor += count
            assert count == page_rows == len(expected) and nulls == expected.count(None)
            assert repetitions == 0 and not flag
            if field.nullable:
                assert HYBRID(stored[:definitions], 1, count) == [int(v is not None) for v in expected]
            else:
                assert definitions == nulls == 0
            suffix = stored[definitions:]
            if tag == 8:
                indices = HYBRID(suffix[1:], suffix[0], count - nulls)
                assert len(indices) == count - nulls and all(0 <= i < len(entries) for i in indices)
                values = [entries[i] for i in indices]
            else:
                assert tag == 0 and len(suffix) == 8 * (count - nulls)
                values = [word for word, in struct.iter_unpack("<q", suffix)]
            assert values == [v for v in expected if v is not None]
            tags.append(tag)
        assert cursor == len(ticks) and tags == [8, 0, 0] and READ(native, index) == ticks


def inspect_assembly(wire, field, parts, rows):
    native = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
    assert native.schema_arrow.field(1).equals(field) and native.num_row_groups == len(parts)
    captured = []
    for index, ((source, original), expected, codec) in enumerate(zip(parts, rows, (0, 7, 0), strict=True)):
        for column, expected_codec in ((0, 7 - codec), (1, codec)):
            metadata, frames = FRAMES(wire, index, column)
            prior, originals = FRAMES(source, original, column)
            assert metadata[4] == prior[4] == (TType.I32, expected_codec)
            assert metadata[5][1] == len(expected) == native.metadata.row_group(index).num_rows
            for actual, before in zip(frames, originals, strict=True):
                assert (actual[1], actual[2] - actual[0], actual[3]) == (
                    before[1], before[2] - before[0], before[3])
            if column == 1:
                assert frames[0][0] == metadata[11][1] and frames[1][0] == metadata[9][1]
                captured.append(frames)
        assert READ(native, index) == expected
        print(f"{field.type}, nullable={field.nullable}, group {index}: selected original codec {codec}")
    return captured


def cases(lib):
    producers, wires, outputs, captures = {}, {}, {}, {}
    for label, field, rows in (
        ("nullable", pa.field("ticks", pa.timestamp("ns", "UTC")), LZ4_V2["LITERAL"]),
        ("required", pa.field("ticks", pa.timestamp("us"), nullable=False), REQUIRED["ROWS"]),
    ):
        zero_rows = [list(reversed(group)) for group in rows]
        zero = PRODUCE(field, zero_rows, page="2.0", fallback=True, codec={"ticks": "NONE", "decoy": "LZ4"})
        lz4 = PRODUCE(field, rows, page="2.0", fallback=True, codec={"ticks": "LZ4", "decoy": "NONE"})
        producers[f"zero_{label}"] = zero
        producers[f"lz4_{label}"] = lz4
        inspect_uncompressed(zero, field, zero_rows)
        LZ4_V2["inspect"](lz4, field, rows, [[(8, False), (0, True), (0, True)]] * 2, lib)
        parts = [(zero, 0), (lz4, 1), (zero, 1)]
        stitched = ASSEMBLE(parts)
        expected = [zero_rows[0], rows[1], zero_rows[1]]
        name = f"assembled_{label}"
        wires[name] = stitched
        outputs[name] = field, expected, [0, 7, 0]
        captures[label] = inspect_assembly(stitched, field, parts, expected)

    good = wires["assembled_required"]
    field, rows, _ = outputs["assembled_required"]
    reference, plain = captures["required"][1][1:3]
    wires["mutated_lz4_crc"], crc_evidence = CRC(good, reference)
    corrupt_later, _ = CRC(good, plain)
    wires["mutated_competing_lz4_crc"], _ = CRC(corrupt_later, reference)
    MIXED["assert_bad_crc"](wires["mutated_lz4_crc"], 1, rows)
    MIXED["assert_bad_crc"](wires["mutated_competing_lz4_crc"], 1, rows)

    def relabel(footer):
        selected = THRIFT["column_metadata"](footer, 2, 1)
        assert selected[4] == (TType.I32, 0)
        selected[4] = TType.I32, 7

    wrong_codec = THRIFT["rewrite_footer"](good, relabel)
    wires["mutated_wrong_codec"] = wrong_codec
    meta, frames = FRAMES(wrong_codec, 2)
    assert meta[4] == (TType.I32, 7) and frames == captures["required"][2]
    offset, header, _, raw = frames[0]
    assert LZ4["reference_decode"](lib, raw, header[2][1]) is None
    read_wrong = pq.ParquetFile(pa.BufferReader(wrong_codec), page_checksum_verification=True)
    assert [READ(read_wrong, i) for i in (0, 1)] == rows[:2]
    try:
        READ(read_wrong, 2)
    except (pa.ArrowException, OSError):
        pass
    else:
        raise AssertionError("PyArrow accepted the uncompressed group relabeled LZ4_RAW")

    v1 = PRODUCE(field, [rows[1]], page="1.0", fallback=True, codec={"ticks": "LZ4", "decoy": "NONE"})
    producers["lz4_v1_control"] = v1
    late_v1 = ASSEMBLE([(producers["zero_required"], 0), (v1, 0)])
    wires["assembled_late_v1"] = late_v1
    v1_meta, (_, first_v1, *_) = FRAMES(late_v1, 1)
    assert v1_meta[4][1] == 7 and first_v1[1][1][1] == 0
    old = pq.ParquetFile(pa.BufferReader(late_v1), page_checksum_verification=True)
    assert [READ(old, i) for i in (0, 1)] == rows[:2]
    first_expanded = {
        label: sum(page[1][2][1] for page in collection[1]) for label, collection in captures.items()
    }
    return producers, wires, outputs, [
        *crc_evidence, offset, first_v1[0], first_expanded["required"], first_expanded["nullable"]]


def manifest(producers, wires):
    return {key: {name: sha256(wire).hexdigest() for name, wire in files.items()}
            for key, files in (("producers", producers), ("assemblies_and_controls", wires))}


def main():
    assert platform.python_implementation() == "CPython" and platform.python_version() == "3.13.5"
    assert pa.__version__ == "26.0.1" and version("thrift") == "0.25.0"
    with TemporaryDirectory(prefix="parquet-timestamp-mixed-codec-v2-lz4-") as scratch:
        directory = Path(scratch)
        producers, wires, outputs, evidence = cases(LZ4["build_reference"](directory))
        assert manifest(producers, wires) == json.loads((HERE / "fixtures.json").read_text())
        for name, wire in (producers | wires).items():
            (directory / f"{name}.parquet").write_bytes(wire)
        for name, (_, rows, codecs) in outputs.items():
            (directory / f"{name}.rows").write_text("\n".join(
                str(codec) + "," + ",".join("null" if tick is None else str(tick) for tick in group)
                for codec, group in zip(codecs, rows, strict=True)))
        subprocess.run([ROOT / ".lake/build/bin/parquet-timestamp-mixed-codec-v2-lz4-regression",
                        directory, *map(str, evidence)], cwd=ROOT, check=True)
        assert {file.stem for file in directory.glob("*.arrows")} == set(outputs)
        for name, (field, rows, _) in outputs.items():
            VERIFY_IPC((directory / f"{name}.arrows").read_bytes(), field, rows)


if __name__ == "__main__":
    main()
