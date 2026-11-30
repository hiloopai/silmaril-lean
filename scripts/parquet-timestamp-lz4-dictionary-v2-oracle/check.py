"""Inspect original nullable TIMESTAMP V2 dictionary/fallback carriers and emitted IPC."""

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
FALLBACK = runpy.run_path(str(HERE.parent / "parquet-timestamp-snappy-fallback-oracle/check.py"))
LZ4, SCALAR, EDIT, THRIFT, SNAPPY = (
    V1[key] for key in ("LZ4", "SCALAR", "EDIT", "THRIFT", "SNAPPY")
)
LITERAL = V1["ROWS"]
COMPRESSED = [[-(2**63), None, 2**63 - 1, -(2**63), None, 2**63 - 1, 0, None] * 64,
              [-17, None, 19, -17, None, 19, 0, None] * 192]


def produce_compressed(field):
    schema = pa.schema([pa.field("decoy", pa.int32(), nullable=False), field])
    sink = pa.BufferOutputStream()
    with pq.ParquetWriter(sink, schema, version="2.6", data_page_version="2.0", compression="LZ4",
                          use_dictionary=["ticks"], write_statistics=False, store_schema=False,
                          write_page_checksum=True, write_batch_size=512, max_rows_per_page=512) as writer:
        for group in COMPRESSED:
            writer.write_table(pa.Table.from_arrays([pa.array(range(len(group)), type=pa.int32()),
                pa.array(group, type=pa.int64()).view(field.type)], schema=schema))
    return sink.getvalue().to_pybytes()


def inspect(wire, field, expected_groups, profiles, lib):
    parquet = pq.ParquetFile(pa.BufferReader(wire), page_checksum_verification=True)
    assert parquet.schema_arrow.field(1).equals(field) and parquet.num_row_groups == len(expected_groups)
    footer = SCALAR["MIXED"]["metadata"](wire)
    leaf = THRIFT["list_field"](footer, 2)[2]
    assert leaf[1] == (TType.I32, 2) and leaf[3] == (TType.I32, int(field.nullable))
    assert leaf[4][1] == field.name.encode()
    modern = leaf[10][1][8][1]
    assert modern[1] == (TType.BOOL, field.type.tz == "UTC")
    assert modern[2][1] == {V1["UNIT_TAG"][field.type.unit]: (TType.STRUCT, {})}
    for group, expected in enumerate(expected_groups):
        native = parquet.metadata.row_group(group).column(1)
        meta = THRIFT["column_metadata"](footer, group, 1)
        assert meta[1] == (TType.I32, 2) and meta[4] == (TType.I32, 7)
        assert parquet.metadata.row_group(group).num_rows == meta[5][1] == len(expected)
        assert THRIFT["list_field"](meta, 3) == [b"ticks"]
        assert THRIFT["list_field"](meta, 2) == [0, 3, 8] and 10 not in meta
        frames = list(SNAPPY["raw_frames"](wire, native))
        dictionary, *data = frames
        assert dictionary[0] == meta[11][1] == native.dictionary_page_offset
        assert data[0][0] == meta[9][1] == native.data_page_offset
        assert frames[-1][2] + len(frames[-1][3]) - dictionary[0] == meta[7][1]
        assert sum(start - offset + header[2][1] for offset, header, start, _ in frames) == meta[6][1]
        assert all(zlib.crc32(body) == header[4][1] % 2**32 for _, header, _, body in frames)
        _, header, _, body = dictionary
        assert header[1][1] == 2 and header[7][1][2][1] == 0
        entries = [word for word, in struct.iter_unpack("<q", V1["unpack"](lib, header, body))]
        assert len(entries) == header[7][1][1][1]

        cursor, observed = 0, []
        for offset, header, _, stored in data:
            assert header[1][1] == 3 and header[3][1] == len(stored)
            info = header[8][1]
            count, nulls, rows, tag, definition, repetition = (info[key][1] for key in range(1, 7))
            assert count == rows and repetition == 0 and definition <= min(header[2][1], header[3][1])
            slots = expected[cursor:cursor + count]
            cursor += count
            assert len(slots) == count and slots.count(None) == nulls
            valid = [int(tick is not None) for tick in slots]
            prefix, suffix = stored[:definition], stored[definition:]
            if field.nullable:
                assert SNAPPY["hybrid"](prefix, 1, count) == valid
            else:
                assert definition == 0 and nulls == 0 and prefix == b""
            flag = info.get(7, (TType.BOOL, True))[1]
            size = header[2][1] - definition
            if flag:
                values = LZ4["reference_decode"](lib, suffix, size)
                assert values is not None
            else:
                assert header[2][1] == header[3][1]
                values = suffix
            assert len(values) == size and len(values) > 0
            if tag == 8:
                indices = SNAPPY["hybrid"](values[1:], values[0], sum(valid))
                assert len(indices) == sum(valid) and all(0 <= i < len(entries) for i in indices)
                actual = [entries[i] for i in indices]
            else:
                assert tag == 0
                actual = [word for word, in struct.iter_unpack("<q", values)]
            assert actual == [tick for tick in slots if tick is not None]
            observed.append((tag, flag))
            print(f"group {group} at {offset}: V2 tag {tag}, compressed {flag}, {definition} raw definition bytes")
        assert observed == profiles[group]
        assert cursor == len(expected) and SNAPPY["read_group"](parquet, group) == expected


def edit_header(wire, page, edit):
    def change(header, body):
        edit(header, header[8][1])
        return EDIT["encode"](header, body)
    return V1["replace_page"](wire, page, change)


def change_info(key, value, kind=TType.I32):
    return lambda header, info: info.__setitem__(key, (kind, value))


def negatives(literal, compressed, fallback, lib):
    _, _, plain_frames = V1["last_frames"](literal)
    dict_offset, dictionary, _, _ = plain_frames[0]
    lit_offset, lit_header, _, lit_body = plain_frames[1]
    info = lit_header[8][1]
    count, nulls, levels = (info[key][1] for key in (1, 2, 5))
    assert not info[7][1] and LZ4["reference_decode"](lib, lit_body[levels:], len(lit_body)-levels) is None
    _, _, compressed_frames = V1["last_frames"](compressed)
    _, _, fallback_frames = V1["last_frames"](fallback)
    comp_off, comp_header, _, comp_body = compressed_frames[1]
    comp_info = comp_header[8][1]
    index_bytes = comp_header[2][1] - comp_info[5][1]
    index_count = comp_info[1][1] - comp_info[2][1]
    assert all(header[2][1] - header[8][1][5][1] == index_bytes for _, header, _, _ in compressed_frames[1:])
    assert all(header[8][1][1][1] - header[8][1][2][1] == index_count for _, header, _, _ in compressed_frames[1:])
    assert comp_info[7][1] and comp_header[3][1] < comp_header[2][1]

    def bad_level_run(header, body):
        return EDIT["encode"](header, bytes(levels) + body[levels:])

    def bad_crc(header, body):
        return EDIT["encode"](header, bytes([body[0] ^ 1]) + body[1:], crc=False)

    def bad_indices(header, body):
        entries = dictionary[7][1][1][1]
        expected = count - nulls
        suffix = bytes([entries.bit_length(), expected * 2, entries])
        assert SNAPPY["hybrid"](suffix[1:], suffix[0], expected) == [entries] * expected
        header[2] = TType.I32, levels + len(suffix)
        return EDIT["encode"](header, body[:levels] + suffix)

    _, ref_header, _, ref_body = fallback_frames[1]
    wires = {
        "header_nulls_invalid": edit_header(literal, 1, change_info(2, count + 1)),
        "header_nulls_mismatch": edit_header(literal, 1, change_info(2, nulls + 1)),
        "header_rows_mismatch": edit_header(literal, 1, change_info(3, count - 1)),
        "header_level_extent": edit_header(literal, 1, change_info(5, len(lit_body) + 1)),
        "header_repetition": edit_header(literal, 1, change_info(6, 1)),
        "header_flag_type": edit_header(literal, 1, change_info(7, 1)),
        "header_false_on_compressed": edit_header(compressed, 1, change_info(7, False, TType.BOOL)),
        "header_true_on_literal": edit_header(literal, 1, change_info(7, True, TType.BOOL)),
        "header_expanded_extent": edit_header(compressed, 1,
            lambda header, _: header.__setitem__(2, (TType.I32, header[2][1] + 1))),
        "body_bad_definition_run": V1["replace_page"](literal, 1, bad_level_run),
        "body_definition_crc": V1["replace_page"](literal, 1, bad_crc),
        "body_index_oob": V1["replace_page"](literal, 1, bad_indices),
        "page_return_to_dictionary": V1["replace_page"](fallback, 3,
            lambda _, __: EDIT["encode"](ref_header, ref_body)),
    }
    _, crc_header, _, corrupted = V1["last_frames"](wires["body_definition_crc"])[2][1]
    computed = zlib.crc32(corrupted)
    assert computed != crc_header[4][1] % 2**32
    evidence = [lit_offset, comp_off, compressed_frames[2][0], fallback_frames[3][0],
                crc_header[4][1] % 2**32, computed, dictionary[7][1][1][1], dict_offset, dictionary[2][1],
                sum(header[2][1] for _, header, _, _ in compressed_frames), index_bytes, index_count]
    for name, wire in wires.items():
        original = (compressed if name in {"header_false_on_compressed", "header_expanded_extent"}
                    else fallback if name == "page_return_to_dictionary" else literal)
        _, column = SCALAR["metadata"](original, 0)
        _, retained = SCALAR["metadata"](wire, 0)
        assert column == retained
        start, stop = SCALAR["MIXED"]["column_extent"](column)
        assert wire[start:stop] == original[start:stop]
    return wires, evidence


def fixtures(lib):
    literal_field = pa.field("ticks", pa.timestamp("us", "UTC"))
    compressed_field = pa.field("ticks", pa.timestamp("ns"))
    fallback_field = pa.field("ticks", pa.timestamp("ms", "UTC"))
    fallback_rows = FALLBACK["groups"]()
    literal = V1["produce"](literal_field, LITERAL, page="2.0")
    compressed = produce_compressed(compressed_field)
    fallback = FALLBACK["DICTIONARY"]["produce"]("ms", "UTC", "2.0", codec="LZ4", fallback=True,
        groups=fallback_rows, checksum=True, fallback_batch_size=FALLBACK["BATCH"])
    omitted = edit_header(compressed, 1, lambda _, info: info.pop(7))
    original, adjusted = V1["last_frames"](compressed)[2][1], V1["last_frames"](omitted)[2][1]
    assert original[3] == adjusted[3] and original[1][8][1][7] == (TType.BOOL, True)
    assert 7 not in adjusted[1][8][1]
    schema = V1["produce"](literal_field, [], page="2.0")
    positives = {
        "literal": (literal, literal_field, LITERAL, [[(8, False)], [(8, False)]]),
        "compressed": (compressed, compressed_field, COMPRESSED, [[(8, True)], [(8, True)] * 3]),
        "fallback": (fallback, fallback_field, fallback_rows,
                     [[(8, True), (0, True), (0, False)], [(8, True), (0, False), (0, True)]]),
        "header_omitted_true": (omitted, compressed_field, COMPRESSED, [[(8, True)], [(8, True)] * 3]),
        "schema_only": (schema, literal_field, [], []),
    }
    for name, (wire, field, rows, profiles) in positives.items():
        print(f"{name}:")
        inspect(wire, field, rows, profiles, lib)
    wires, evidence = negatives(literal, compressed, fallback, lib)
    wires.update({name: wire for name, (wire, _, _, _) in positives.items()})
    wires["converted_only"] = SNAPPY["DICTIONARY"]["legacy_micros"](literal)
    assert [SNAPPY["read_group"](SCALAR["OPEN"](wires["converted_only"]), i) for i in range(2)] == LITERAL
    wires["required"] = V1["produce"](literal_field.with_nullable(False), [[-1, 0]], page="2.0")
    wires["v1"] = V1["produce"](literal_field, LITERAL)
    v1_file = SCALAR["OPEN"](wires["v1"])
    v1_data = list(SNAPPY["raw_frames"](wires["v1"], v1_file.metadata.row_group(0).column(1)))[1]
    assert v1_data[1][1][1] == 0
    literal_file = SCALAR["OPEN"](literal)
    evidence.extend((v1_data[0], literal_file.metadata.row_group(0).column(1).data_page_offset))
    return wires, positives, evidence


def main():
    assert platform.python_implementation() == "CPython" and platform.python_version() == "3.13.5"
    assert pa.__version__ == "26.0.1" and version("thrift") == "0.25.0"
    with TemporaryDirectory(prefix="parquet-timestamp-lz4-dictionary-v2-") as scratch:
        directory = Path(scratch)
        wires, positives, evidence = fixtures(LZ4["build_reference"](directory))
        hashes = {name: sha256(wire).hexdigest() for name, wire in wires.items()}
        assert hashes == json.loads((HERE / "fixtures.json").read_text()), hashes
        for name, wire in wires.items():
            (directory / f"{name}.parquet").write_bytes(wire)
        for name, (_, _, groups, _) in positives.items():
            (directory / f"{name}.rows").write_text("\n".join(
                ",".join("null" if tick is None else str(tick) for tick in group) for group in groups))
        subprocess.run([ROOT / ".lake/build/bin/parquet-timestamp-lz4-dictionary-v2-regression",
                        directory, *map(str, evidence)], cwd=ROOT, check=True)
        assert {output.stem for output in directory.glob("*.arrows")} == set(positives)
        for name, (_, field, groups, _) in positives.items():
            SCALAR["VERIFY_IPC"]((directory / f"{name}.arrows").read_bytes(), field, groups)


if __name__ == "__main__":
    main()
