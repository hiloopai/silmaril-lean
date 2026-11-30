"""Check pinned original required V2 LZ4_RAW dictionaries and emitted Arrow IPC."""

from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path
import platform
import random
import runpy
import subprocess
from tempfile import TemporaryDirectory
import zlib

import pyarrow as pa
from thrift.Thrift import TType


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
V2 = runpy.run_path(str(HERE.parent / "parquet-timestamp-lz4-dictionary-v2-oracle/check.py"))
REQUIRED_V1 = runpy.run_path(str(HERE.parent / "parquet-timestamp-required-lz4-dictionary-v1-oracle/check.py"))
EDIT, LZ4, SCALAR, SNAPPY, THRIFT = (V2[key] for key in ("EDIT", "LZ4", "SCALAR", "SNAPPY", "THRIFT"))
PRODUCE, LAST_FRAMES, REPLACE = (V2["V1"][key] for key in ("produce", "last_frames", "replace_page"))
EDIT_HEADER, CHANGE = V2["edit_header"], V2["change_info"]

ROWS = REQUIRED_V1["ROWS"]
MIN, MAX = -(2**63), 2**63 - 1
COMPRESSED = [[0, 3, -1, MIN, MAX, 0, 3, -1] * 64, [-17, 19, -17, 19, 0, -17, 19, 0] * 192]
LARGE_PAGES = dict(write_batch_size=512, max_rows_per_page=512)


def bad_crc(header, body):
    return EDIT["encode"](header, bytes([body[0] ^ 1]) + body[1:], crc=False)


def change_body(header, body):
    header[2] = TType.I32, len(body)
    return EDIT["encode"](header, body)


def mutations(wires, lib):
    literal, compressed, small, fallback = (
        wires[key] for key in ("literal_us_UTC", "compressed", "small_fallback", "fallback"))
    _, literal_meta, literal_frames = LAST_FRAMES(literal)
    _, _, compressed_frames = LAST_FRAMES(compressed)
    _, _, small_frames = LAST_FRAMES(small)
    _, _, fallback_frames = LAST_FRAMES(fallback)
    _, _, optional_frames = LAST_FRAMES(wires["optional"])
    dictionary, reference = literal_frames
    lit_offset, lit_header, _, lit_body = reference
    comp_offset, comp_header, _, comp_body = compressed_frames[1]
    _, opt_header, _, opt_body = optional_frames[1]
    assert opt_header[8][1][2][1] == 0 < opt_header[8][1][5][1]
    assert lit_header[8][1][7] == (TType.BOOL, False)
    assert comp_header[8][1][7] == (TType.BOOL, True)
    assert LZ4["reference_decode"](lib, lit_body, len(lit_body)) is None
    assert LZ4["reference_decode"](lib, comp_body + b"\x00", comp_header[2][1]) is None

    values = lit_header[8][1][1][1]
    entries = dictionary[1][7][1][1][1]
    invalid = bytes([entries.bit_length(), values * 2, entries])
    assert SNAPPY["hybrid"](invalid[1:], invalid[0], values) == [entries] * values
    _, small_ref, _, small_body = small_frames[1]
    plain = fallback_frames[2]
    assert plain[1][8][1][7] == (TType.BOOL, False)
    bad_index = REPLACE(literal, 1, lambda h, _: change_body(h, invalid))

    edits = {
        "header_nulls_present": (small, EDIT_HEADER(small, 1, CHANGE(2, 1))),
        "header_nulls_over_values": (literal, EDIT_HEADER(literal, 1, CHANGE(2, values + 1))),
        "header_rows_short": (literal, EDIT_HEADER(literal, 1, CHANGE(3, values - 1))),
        "header_rows_over_values": (literal, EDIT_HEADER(literal, 1, CHANGE(3, values + 1))),
        "header_repetition": (literal, EDIT_HEADER(literal, 1, CHANGE(6, 1))),
        "header_definition_extent": (literal, EDIT_HEADER(literal, 1, CHANGE(5, len(lit_body) + 1))),
        "optional_definition_body": (literal, REPLACE(literal, 1, lambda _, __: EDIT["encode"](opt_header, opt_body))),
        "header_flag_type": (literal, EDIT_HEADER(literal, 1, CHANGE(7, 1))),
        "header_literal_on_compressed": (compressed, EDIT_HEADER(compressed, 1, CHANGE(7, False, TType.BOOL))),
        "header_compressed_on_literal": (literal, EDIT_HEADER(literal, 1, CHANGE(7, True, TType.BOOL))),
        "header_expanded_size": (compressed, EDIT_HEADER(compressed, 1,
            lambda h, _: h.__setitem__(2, (TType.I32, h[2][1] + 1)))),
        "body_raw_tail": (compressed, REPLACE(compressed, 1, lambda h, b: EDIT["encode"](h, b + b"\x00"))),
        "body_index_oob": (literal, bad_index),
        "body_index_count": (literal, REPLACE(literal, 1, lambda h, _: change_body(h, bytes([0, 2 * (values + 1)])))),
        "body_reference_crc": (compressed, REPLACE(compressed, 1, bad_crc)),
        "body_dictionary_crc": (literal, REPLACE(literal, 0, bad_crc)),
        "body_plain_tail": (fallback, REPLACE(fallback, 2, lambda h, b: change_body(h, b + b"\x00" * 8))),
        "page_return_to_dictionary": (small, REPLACE(small, 3, lambda _, __: EDIT["encode"](small_ref, small_body))),
        "group_count": (literal, EDIT_HEADER(literal, 1,
            lambda _, info: info.update({i: (TType.I32, values + 1) for i in (1, 3)}))),
    }
    # Two validly framed pages with broken payload CRCs. The earlier original
    # reference must win, even though the later page is also corrupt.
    edits["two_payload_failures"] = (compressed, REPLACE(edits["body_reference_crc"][1], 2, bad_crc))
    negatives = {}
    for name, (original, wire) in edits.items():
        _, old = SCALAR["metadata"](original, 0)
        _, new = SCALAR["metadata"](wire, 0)
        start, stop = SCALAR["MIXED"]["column_extent"](old)
        assert old == new and wire[start:stop] == original[start:stop], name
        negatives[name] = wire

    crc_evidence = []
    for name, index in (("body_reference_crc", 1), ("body_dictionary_crc", 0)):
        _, header, _, stored = LAST_FRAMES(negatives[name])[2][index]
        assert header[4][1] % 2**32 != zlib.crc32(stored)
        crc_evidence.extend([header[4][1] % 2**32, zlib.crc32(stored)])

    v1 = SCALAR["OPEN"](wires["v1"]).metadata.row_group(0).column(1)
    v2 = SCALAR["OPEN"](literal).metadata.row_group(0).column(1)
    budget_pages = compressed_frames[1:]
    expanded = sum(h[2][1] for _, h, _, _ in compressed_frames)
    index_bytes, index_count = comp_header[2][1], comp_header[8][1][1][1]
    assert all(h[2][1] == index_bytes and h[8][1][1][1] == index_count for _, h, _, _ in budget_pages)
    evidence = [lit_offset, small_frames[1][0], comp_offset, compressed_frames[2][0],
                dictionary[0], entries, dictionary[1][2][1], literal_meta[7][1],
                *crc_evidence, plain[0], small_frames[3][0], expanded, index_bytes, index_count,
                v1.data_page_offset, v2.data_page_offset, lit_header[2][1]]
    return negatives, evidence


def fixtures(lib):
    wires, positives = {}, {}
    for unit in V2["V1"]["UNIT_TAG"]:
        for zone in (None, "UTC"):
            field = pa.field("ticks", pa.timestamp(unit, zone), nullable=False)
            name = f"literal_{unit}_{zone or 'local'}"
            wires[name] = PRODUCE(field, ROWS, page="2.0")
            positives[name] = field, ROWS, [[(8, False)]] * 2
    micros = positives["literal_us_UTC"][0]
    nanos = positives["literal_ns_local"][0]
    millis = positives["literal_ms_UTC"][0]
    wires["compressed"] = PRODUCE(nanos, COMPRESSED, page="2.0", **LARGE_PAGES)
    profiles = [[(8, True)], [(8, True)] * 3]
    positives["compressed"] = nanos, COMPRESSED, profiles
    wires["header_omitted_true"] = EDIT_HEADER(wires["compressed"], 1, lambda _, info: info.pop(7))
    original, edited = (LAST_FRAMES(wires[name])[2][1] for name in ("compressed", "header_omitted_true"))
    assert original[3] == edited[3] and original[1][8][1][7] == (TType.BOOL, True) and 7 not in edited[1][8][1]
    positives["header_omitted_true"] = nanos, COMPRESSED, profiles

    wires["small_fallback"] = PRODUCE(micros, ROWS, page="2.0", fallback=True)
    positives["small_fallback"] = micros, ROWS, [[(8, False), (0, True), (0, True)]] * 2
    rng = random.Random(2)
    noise = [rng.getrandbits(63) for _ in range(512)]
    fallback_rows = [COMPRESSED[1][:512] + [3] * 512 + noise, COMPRESSED[0] + noise + [-7] * 512]
    wires["fallback"] = PRODUCE(millis, fallback_rows, page="2.0", **LARGE_PAGES,
                                dictionary_pagesize_limit=8, data_page_size=256)
    positives["fallback"] = millis, fallback_rows, [
        [(8, True), (0, True), (0, False)], [(8, True), (0, False), (0, True)]]
    wires["schema_only"] = PRODUCE(nanos, [], page="2.0")
    positives["schema_only"] = nanos, [], []
    for name, (field, rows, expected) in positives.items():
        print(name)
        V2["inspect"](wires[name], field, rows, expected, lib)

    wires["optional"] = PRODUCE(micros.with_nullable(True), ROWS, page="2.0")
    wires["v1"] = PRODUCE(micros, ROWS)
    wires["plain"] = SCALAR["produce"](micros, ROWS, "2.0", "LZ4", checksum=True, encoding="PLAIN")
    wires["other_codec"] = PRODUCE(micros, ROWS, page="2.0", codec="SNAPPY")
    wires["converted_only"] = SNAPPY["DICTIONARY"]["legacy_micros"](wires["literal_us_UTC"])
    converted = SCALAR["OPEN"](wires["converted_only"])
    assert [SNAPPY["read_group"](converted, i) for i in range(2)] == ROWS
    negatives, evidence = mutations(wires, lib)
    return wires | negatives, positives, evidence


def main():
    assert platform.python_implementation() == "CPython" and platform.python_version() == "3.13.5"
    assert pa.__version__ == "26.0.1" and version("thrift") == "0.25.0"
    with TemporaryDirectory(prefix="parquet-timestamp-required-lz4-dictionary-v2-") as scratch:
        directory = Path(scratch)
        wires, positives, evidence = fixtures(LZ4["build_reference"](directory))
        hashes = {name: sha256(wire).hexdigest() for name, wire in wires.items()}
        assert hashes == json.loads((HERE / "fixtures.json").read_text()), hashes
        for name, wire in wires.items():
            (directory / f"{name}.parquet").write_bytes(wire)
        for name, (_, rows, _) in positives.items():
            (directory / f"{name}.rows").write_text("\n".join(",".join(map(str, group)) for group in rows))
        subprocess.run([ROOT / ".lake/build/bin/parquet-timestamp-required-lz4-dictionary-v2-regression",
                        directory, *map(str, evidence)], cwd=ROOT, check=True)
        assert {path.stem for path in directory.glob("*.arrows")} == set(positives)
        for name, (field, rows, _) in positives.items():
            SCALAR["VERIFY_IPC"]((directory / f"{name}.arrows").read_bytes(), field, rows)


if __name__ == "__main__":
    main()
