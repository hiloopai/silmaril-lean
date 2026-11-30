"""Independently inspect V1 LZ4_RAW timestamp dictionaries and read emitted Arrow IPC."""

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
BASE = runpy.run_path(str(HERE.parent / "parquet-timestamp-lz4-raw-oracle/check.py"))
SNAPPY = runpy.run_path(str(HERE.parent / "parquet-timestamp-snappy-dictionary-oracle/check.py"))
LZ4, SCALAR, EDIT = (BASE[key] for key in ("LZ4", "SCALAR", "EDIT"))
THRIFT = SCALAR["THRIFT"]
MIN, MAX = -(2**63), 2**63 - 1
ROWS = [[MIN, None, -1, MAX, -1, None, 0, 1] * 3, [MAX, 5, None, MIN, 5, None, 8, -7] * 3]
UNIT_TAG = {"ms": 1, "us": 2, "ns": 3}


def produce(field, rows, *, fallback=False, page="1.0", codec="LZ4", **page_options):
    schema = pa.schema([pa.field("decoy", pa.int32(), nullable=False), field])
    sink = pa.BufferOutputStream()
    cuts = dict(dictionary_pagesize_limit=8, write_batch_size=8, data_page_size=24) if fallback else {}
    cuts.update(page_options)
    with pq.ParquetWriter(sink, schema, version="2.6", data_page_version=page, compression=codec,
                          use_dictionary=["ticks"], write_statistics=False, store_schema=False,
                          write_page_checksum=True, **cuts) as writer:
        for group in rows:
            writer.write_table(pa.Table.from_arrays([pa.array(range(len(group)), type=pa.int32()),
                pa.array(group, type=pa.int64()).view(field.type)], schema=schema))
    return sink.getvalue().to_pybytes()


def unpack(lib, header, stored):
    assert header[3][1] == len(stored)
    decoded = LZ4["reference_decode"](lib, stored, header[2][1])
    assert decoded is not None and len(decoded) == header[2][1]
    return decoded


def inspect(wire, field, groups, tags, lib):
    parquet = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
    assert parquet.schema_arrow.field(1).equals(field) and parquet.num_row_groups == len(groups)
    footer = SCALAR["MIXED"]["metadata"](wire)
    leaf = THRIFT["list_field"](footer, 2)[2]
    assert leaf[1] == (TType.I32, 2) and leaf[3] == (TType.I32, 1)
    modern = leaf[10][1][8][1]
    assert modern[1] == (TType.BOOL, field.type.tz == "UTC")
    assert modern[2][1] == {UNIT_TAG[field.type.unit]: (TType.STRUCT, {})}
    for group, expected in enumerate(groups):
        native = parquet.metadata.row_group(group).column(1)
        metadata = THRIFT["column_metadata"](footer, group, 1)
        assert metadata[1] == (TType.I32, 2) and metadata[4] == (TType.I32, 7)
        assert metadata[5][1] == len(expected) and THRIFT["list_field"](metadata, 3) == [b"ticks"]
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
        entries = [word for word, in struct.iter_unpack("<q", unpack(lib, header, body))]
        assert len(entries) == header[7][1][1][1]
        assert [header[5][1][2][1] for _, header, _, _ in data] == tags
        cursor = 0
        for _, header, _, stored in data:
            assert header[1][1] == 0 and [header[5][1][i][1] for i in (3, 4)] == [3, 3]
            count, tag = (header[5][1][i][1] for i in (1, 2))
            slots = expected[cursor:cursor + count]
            cursor += count
            assert len(slots) == count
            expanded = unpack(lib, header, stored)
            level_size, = struct.unpack_from("<I", expanded)
            prefix, values = expanded[4:4 + level_size], expanded[4 + level_size:]
            valid = [int(tick is not None) for tick in slots]
            assert SNAPPY["hybrid"](prefix, 1, count) == valid
            if tag == 8:
                indices = SNAPPY["hybrid"](values[1:], values[0], sum(valid))
                actual = [entries[i] for i in indices]
            else:
                assert tag == 0
                actual = [word for word, in struct.iter_unpack("<q", values)]
            assert actual == [tick for tick in slots if tick is not None]
        assert cursor == len(expected) and SNAPPY["read_group"](parquet, group) == expected
        print(f"group {group}: codec 7, {len(entries)} PLAIN dictionary entries, data tags {tags}")


def last_frames(wire):
    footer, column = SCALAR["metadata"](wire, 1)
    start, stop = SCALAR["MIXED"]["column_extent"](column)
    return footer, column, list(SCALAR["FRAMES"](wire, start, stop))


def replace_page(wire, index, edit):
    """Splice the last column and repair its original Compact footer extents."""
    footer, column, frames = last_frames(wire)
    start, stop = SCALAR["MIXED"]["column_extent"](column)
    footer_size, = struct.unpack_from("<I", wire, len(wire) - 8)
    assert stop == len(wire) - 8 - footer_size
    offset, header, payload, body = frames[index]
    replacement = edit(header, body)
    chunk = wire[start:offset] + replacement + wire[payload + len(body):stop]
    rebuilt = list(SCALAR["FRAMES"](chunk, 0, len(chunk)))
    raw_size = sum(payload - offset + header[2][1] for offset, header, payload, _ in rebuilt)
    group = THRIFT["list_field"](footer, 4)[1]
    for key, delta in ((2, raw_size - column[6][1]), (6, len(chunk) - column[7][1])):
        if key in group:
            group[key] = TType.I64, group[key][1] + delta
    column[6], column[7] = (TType.I64, raw_size), (TType.I64, len(chunk))
    column[9] = TType.I64, start + rebuilt[1][0]
    encoded = THRIFT["encode"](footer)
    return wire[:start] + chunk + encoded + struct.pack("<I", len(encoded)) + b"PAR1"


def negatives(fallback, lib):
    _, _, frames = last_frames(fallback)
    dict_offset, dictionary, _, dict_body = frames[0]
    ref_offset, reference, _, ref_body = frames[1]
    entries = dictionary[7][1][1][1]
    decoded = unpack(lib, reference, ref_body)
    prefix_size = 4 + struct.unpack_from("<I", decoded)[0]
    present = sum(tick is not None for tick in ROWS[1][:8])
    assert 0 < entries < 128 and 0 < present < 64
    invalid = bytes([entries.bit_length(), present * 2, entries])
    assert SNAPPY["hybrid"](invalid[1:], invalid[0], present) == [entries] * present

    def indices(suffix):
        def edit(header, stored):
            plain = decoded[:prefix_size] + suffix
            header[2] = TType.I32, len(plain)
            return EDIT["encode"](header, LZ4["reference_encode"](lib, plain))
        return edit

    def bad_crc(header, body):
        return EDIT["encode"](header, body[:-1] + bytes([body[-1] ^ 1]), crc=False)

    def bad_dictionary_tag(header, body):
        header[7][1][2] = TType.I32, 2
        return EDIT["encode"](header, body)

    edits = {
        "index_oob": (1, indices(invalid)),
        "index_width": (1, indices(b"\x21")),
        "dictionary_crc": (0, bad_crc),
        "dictionary_legacy_tag": (0, bad_dictionary_tag),
        "second_dictionary": (2, lambda h, b: EDIT["encode"](dictionary, dict_body)),
        "return_to_dictionary": (3, lambda h, b: EDIT["encode"](reference, ref_body)),
    }
    wires = {name: replace_page(fallback, index, edit) for name, (index, edit) in edits.items()}
    for name, wire in wires.items():
        _, original = SCALAR["metadata"](fallback, 0)
        _, retained = SCALAR["metadata"](wire, 0)
        assert original == retained
        start, stop = SCALAR["MIXED"]["column_extent"](original)
        assert wire[start:stop] == fallback[start:stop], name
    _, header, _, corrupt = last_frames(wires["dictionary_crc"])[2][0]
    assert header[4][1] % 2**32 != zlib.crc32(corrupt)
    _, _, original_first = last_frames(fallback)
    expanded = sum(header[2][1] for _, header, _, _ in original_first)
    assert max(header[2][1] for _, header, _, _ in original_first) < expanded - 1
    return wires, [dict_offset, ref_offset, frames[2][0], frames[3][0], entries,
                   header[4][1] % 2**32, zlib.crc32(corrupt), expanded, dictionary[2][1]]


def fixtures(lib):
    wires, positives = {}, {}
    for unit in UNIT_TAG:
        for zone in (None, "UTC"):
            field = pa.field("ticks", pa.timestamp(unit, zone))
            name = f"dictionary_{unit}_{zone or 'local'}"
            wires[name] = produce(field, ROWS)
            positives[name] = field, ROWS
            inspect(wires[name], field, ROWS, [8], lib)
    field = pa.field("ticks", pa.timestamp("us", "UTC"))
    wires["fallback"] = produce(field, ROWS, fallback=True)
    positives["fallback"] = field, ROWS
    inspect(wires["fallback"], field, ROWS, [8, 0, 0], lib)
    wires["schema_only"] = produce(field, [])
    positives["schema_only"] = field, []
    inspect(wires["schema_only"], field, [], [], lib)
    wires["converted_only"] = SNAPPY["DICTIONARY"]["legacy_micros"](wires["fallback"])
    converted = SCALAR["OPEN"](wires["converted_only"])
    assert [SNAPPY["read_group"](converted, group) for group in range(2)] == ROWS

    wires["v2"] = produce(field, ROWS, page="2.0")
    wires["required"] = produce(field.with_nullable(False), [[0, 1]])
    wires["snappy"] = produce(field, ROWS, codec="SNAPPY")
    edits, evidence = negatives(wires["fallback"], lib)
    def remove_plain(footer):
        column = THRIFT["column_metadata"](footer, 1, 1)
        element, tags = column[2][1]
        assert element == TType.I32 and tags == [0, 3, 8]
        column[2] = TType.LIST, (element, [3, 8])

    edits["undeclared_plain"] = THRIFT["rewrite_footer"](wires["fallback"], remove_plain)
    parquet = SCALAR["OPEN"](wires["v2"])
    first = list(SNAPPY["raw_frames"](wires["v2"], parquet.metadata.row_group(0).column(1)))[1]
    assert first[1][1][1] == 3
    evidence.append(first[0])
    return wires | edits, positives, evidence


def main():
    assert platform.python_implementation() == "CPython" and platform.python_version() == "3.13.5"
    assert pa.__version__ == "26.0.1" and version("thrift") == "0.25.0"
    with TemporaryDirectory(prefix="parquet-timestamp-lz4-dictionary-") as scratch:
        directory = Path(scratch)
        wires, positives, evidence = fixtures(LZ4["build_reference"](directory))
        hashes = {key: sha256(wire).hexdigest() for key, wire in wires.items()}
        assert hashes == json.loads((HERE / "fixtures.json").read_text()), hashes
        for name, wire in wires.items():
            (directory / f"{name}.parquet").write_bytes(wire)
        subprocess.run([ROOT / ".lake/build/bin/parquet-timestamp-lz4-dictionary-regression",
                        directory, *map(str, evidence)], cwd=ROOT, check=True)
        assert {path.stem for path in directory.glob("*.arrows")} == set(positives)
        for name, (field, groups) in positives.items():
            SCALAR["VERIFY_IPC"]((directory / f"{name}.arrows").read_bytes(), field, groups)


if __name__ == "__main__":
    main()
