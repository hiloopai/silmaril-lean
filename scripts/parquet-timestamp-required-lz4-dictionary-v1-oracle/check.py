"""Check original required V1 TIMESTAMP LZ4_RAW dictionaries and emitted Arrow IPC."""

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
V1 = runpy.run_path(str(HERE.parent / "parquet-timestamp-lz4-dictionary-oracle/check.py"))
EDIT, LZ4, SCALAR, SNAPPY, THRIFT = (V1[key] for key in ("EDIT", "LZ4", "SCALAR", "SNAPPY", "THRIFT"))
PRODUCE, UNPACK, LAST_FRAMES, REPLACE_PAGE = (
    V1[key] for key in ("produce", "unpack", "last_frames", "replace_page"))
MIN, MAX = -(2**63), 2**63 - 1
ROWS = [[MIN, -1, MAX, 0, -1, 1, 0, 1] * 3, [MAX, 5, MIN, -7, 5, 8, 8, -7] * 3]


def inspect(wire, field, groups, tags, lib):
    parquet = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
    assert parquet.schema_arrow.field(1).equals(field) and parquet.num_row_groups == len(groups)
    footer = SCALAR["MIXED"]["metadata"](wire)
    leaf = THRIFT["list_field"](footer, 2)[2]
    assert leaf[1] == (TType.I32, 2) and leaf[3] == (TType.I32, 0) and leaf[4][1] == b"ticks"
    modern = leaf[10][1][8][1]
    assert modern[1] == (TType.BOOL, field.type.tz == "UTC")
    assert modern[2][1] == {V1["UNIT_TAG"][field.type.unit]: (TType.STRUCT, {})}
    for group, expected in enumerate(groups):
        native = parquet.metadata.row_group(group).column(1)
        metadata = THRIFT["column_metadata"](footer, group, 1)
        assert parquet.metadata.row_group(group).num_rows == metadata[5][1] == len(expected)
        assert metadata[1] == (TType.I32, 2) and metadata[4] == (TType.I32, 7)
        assert THRIFT["list_field"](metadata, 3) == [b"ticks"]
        assert THRIFT["list_field"](metadata, 2) == [0, 3, 8] and 10 not in metadata
        frames = list(SNAPPY["raw_frames"](wire, native))
        dictionary, *data = frames
        assert dictionary[0] == metadata[11][1] == native.dictionary_page_offset
        assert data[0][0] == metadata[9][1] == native.data_page_offset
        assert frames[-1][2] + len(frames[-1][3]) - dictionary[0] == metadata[7][1]
        assert sum(start - offset + header[2][1] for offset, header, start, _ in frames) == metadata[6][1]
        assert all(zlib.crc32(body) == header[4][1] % 2**32 for _, header, _, body in frames)
        _, header, _, body = dictionary
        assert header[1][1] == 2 and header[7][1][2][1] == 0
        entries = [word for word, in struct.iter_unpack("<q", UNPACK(lib, header, body))]
        assert len(entries) == header[7][1][1][1]
        assert [header[5][1][2][1] for _, header, _, _ in data] == tags
        actual = []
        for _, header, _, stored in data:
            assert header[1][1] == 0 and [header[5][1][i][1] for i in (3, 4)] == [3, 3]
            count, tag = (header[5][1][i][1] for i in (1, 2))
            expanded = UNPACK(lib, header, stored)
            # A required flat V1 body has no length word or level prefix.
            if tag == 8:
                indices = SNAPPY["hybrid"](expanded[1:], expanded[0], count)
                assert len(indices) == count and all(0 <= index < len(entries) for index in indices)
                actual.extend(entries[index] for index in indices)
            else:
                assert tag == 0 and len(expanded) == count * 8
                actual.extend(word for word, in struct.iter_unpack("<q", expanded))
        assert actual == SNAPPY["read_group"](parquet, group) == expected


def change_data(field, value):
    def edit(header, body):
        header[5][1][field] = TType.I32, value
        return EDIT["encode"](header, body)
    return edit


def relabel_body(lib, expanded):
    def edit(header, _):
        header[2] = TType.I32, len(expanded)
        return EDIT["encode"](header, LZ4["reference_encode"](lib, expanded))
    return edit


def bad_crc(header, body):
    return EDIT["encode"](header, body[:-1] + bytes([body[-1] ^ 1]), crc=False)


def mutations(wires, lib):
    original = wires["fallback"]
    _, column, frames = LAST_FRAMES(original)
    dictionary, references, first_plain, final_plain = frames
    entries = dictionary[1][7][1][1][1]
    count = references[1][5][1][1][1]
    malformed = bytes([entries.bit_length(), 2 * count, entries])
    assert SNAPPY["hybrid"](malformed[1:], malformed[0], count) == [entries] * count

    optional = LAST_FRAMES(wires["optional"])[2]
    reference_with_levels = UNPACK(lib, optional[1][1], optional[1][3])
    plain_with_levels = UNPACK(lib, optional[2][1], optional[2][3])
    assert reference_with_levels[1] == 0 and struct.unpack_from("<I", reference_with_levels)[0] > 0
    assert len(plain_with_levels) > 8 * first_plain[1][5][1][1][1]

    edits = {
        "index_oob": (1, relabel_body(lib, malformed)),
        "reference_count": (1, relabel_body(lib, bytes([0, 2 * (count + 1)]))),
        "reference_levels": (1, relabel_body(lib, reference_with_levels)),
        "plain_levels": (2, relabel_body(lib, plain_with_levels)),
        "definition_tag": (1, change_data(3, 4)),
        "repetition_tag": (1, change_data(4, 4)),
        "reference_crc": (1, bad_crc),
        "dictionary_crc": (0, bad_crc),
        "row_count": (3, change_data(1, final_plain[1][5][1][1][1] + 1)),
        "return_to_dictionary": (3, lambda h, b: EDIT["encode"](references[1], references[3])),
        "raw_tail": (1, lambda h, b: EDIT["encode"](h, b + b"\x00")),
    }
    assert LZ4["reference_decode"](lib, references[3] + b"\x00", references[1][2][1]) is None
    negatives = {name: REPLACE_PAGE(original, page, replace) for name, (page, replace) in edits.items()}
    negatives["two_payload_failures"] = REPLACE_PAGE(negatives["index_oob"], 3, bad_crc)
    negatives["bad_header"] = REPLACE_PAGE(original, 2, lambda h, b: EDIT["encode"](h | {2: (TType.I32, -1)}, b))
    negatives["chunk_count"] = THRIFT["rewrite_footer"](original, lambda footer:
        THRIFT["column_metadata"](footer, 1, 1).__setitem__(5, (TType.I64, len(ROWS[1]) + 1)))
    for wire in negatives.values():
        _, chunk = SCALAR["metadata"](original, 0)
        start, stop = SCALAR["MIXED"]["column_extent"](chunk)
        assert wire[start:stop] == original[start:stop]
    # Mutating the first data body leaves that header position fixed. A CRC
    # edit of equal body length also allows independent checksum comparison.
    crc_evidence = []
    for name, page in (("reference_crc", 1), ("dictionary_crc", 0)):
        offset, header, _, stored = LAST_FRAMES(negatives[name])[2][page]
        declared = header[4][1] % 2**32
        actual = zlib.crc32(stored)
        assert declared != actual and offset == frames[page][0]
        crc_evidence.extend([declared, actual])
    v2 = SCALAR["OPEN"](wires["v2"]).metadata.row_group(0).column(1)
    v2_page = list(SNAPPY["raw_frames"](wires["v2"], v2))[1][0]
    multi = LAST_FRAMES(wires["multiple_references"])[2][1:]
    _, first, _, _ = multi[0]
    second_offset, second, _, _ = multi[1]
    return negatives, [
        dictionary[0], references[0], first_plain[0], final_plain[0],
        entries, dictionary[1][2][1], column[7][1], sum(h[2][1] for _, h, _, _ in frames),
        *crc_evidence, v2_page, second_offset, first[2][1], second[2][1], first[5][1][1][1],
        second[5][1][1][1], sum(h[2][1] for _, h, _, _ in multi),
    ]


def fixtures(lib):
    wires, positives = {}, {}

    def positive(name, field, rows, tags, **options):
        wire = PRODUCE(field, rows, **options)
        inspect(wire, field, rows, tags, lib)
        wires[name], positives[name] = wire, (field, rows)

    for unit in V1["UNIT_TAG"]:
        for zone in (None, "UTC"):
            field = pa.field("ticks", pa.timestamp(unit, zone), nullable=False)
            positive(f"dictionary_{unit}_{zone or 'local'}", field, ROWS, [8])

    field = pa.field("ticks", pa.timestamp("us", "UTC"), nullable=False)
    positive("fallback", field, ROWS, [8, 0, 0], fallback=True)
    positive("multiple_references", field, ROWS, [8, 8, 8], data_page_size=8, write_batch_size=8)
    positive("schema_only", field, [], [])
    wires["optional"] = PRODUCE(field.with_nullable(True), ROWS, fallback=True)
    wires["v2"] = PRODUCE(field, ROWS, page="2.0")
    wires["snappy"] = PRODUCE(field, ROWS, codec="SNAPPY")
    wires["plain"] = SCALAR["produce"](field, ROWS, "1.0", "LZ4", checksum=True, encoding="PLAIN")
    wires["converted_only"] = SNAPPY["DICTIONARY"]["legacy_micros"](wires["fallback"])
    converted = SCALAR["OPEN"](wires["converted_only"])
    assert [SNAPPY["read_group"](converted, i) for i in range(len(ROWS))] == ROWS
    negatives, evidence = mutations(wires, lib)
    return wires | negatives, positives, evidence


def main():
    assert platform.python_implementation() == "CPython" and platform.python_version() == "3.13.5"
    assert pa.__version__ == "26.0.1" and version("thrift") == "0.25.0"
    with TemporaryDirectory(prefix="parquet-timestamp-required-lz4-dictionary-v1-") as scratch:
        directory = Path(scratch)
        wires, positives, evidence = fixtures(LZ4["build_reference"](directory))
        hashes = {name: sha256(wire).hexdigest() for name, wire in wires.items()}
        assert hashes == json.loads((HERE / "fixtures.json").read_text()), hashes
        for name, wire in wires.items():
            (directory / f"{name}.parquet").write_bytes(wire)
        subprocess.run([ROOT / ".lake/build/bin/parquet-timestamp-required-lz4-dictionary-v1-regression",
                        directory, *map(str, evidence)], cwd=ROOT, check=True)
        assert {path.stem for path in directory.glob("*.arrows")} == set(positives)
        for name, (field, groups) in positives.items():
            SCALAR["VERIFY_IPC"]((directory / f"{name}.arrows").read_bytes(), field, groups)
        print("PyArrow verified all required field descriptors, signed ticks, batch cuts, V5 and EOS")


if __name__ == "__main__":
    main()
