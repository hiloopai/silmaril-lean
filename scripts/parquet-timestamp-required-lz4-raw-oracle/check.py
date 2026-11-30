"""Compare required TIMESTAMP LZ4_RAW input and emitted IPC with pinned producers."""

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
from thrift.Thrift import TType


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = runpy.run_path(str(HERE.parent / "parquet-timestamp-lz4-raw-oracle/check.py"))
SCALAR, EDIT, LZ4, inspect, frames = (
    BASE[key] for key in ("SCALAR", "EDIT", "LZ4", "inspect", "frames")
)
GROUPS = [[-(2**63), 2**63 - 1, -1, 0, 1], [-0x12345678ABCDEF03], [7] * 400]
TARGET = (2, 1, 1)


def produce(field, groups, page_version):
    return SCALAR["produce"](field, groups, page_version, "LZ4", checksum=True, encoding="PLAIN")


def converted_only(wire):
    thrift = SCALAR["THRIFT"]

    def remove_modern(footer):
        leaf = thrift["list_field"](footer, 2)[2]
        assert leaf[3] == (TType.I32, 0) and leaf[6] == (TType.I32, 10)
        del leaf[10]

    output = thrift["rewrite_footer"](wire, remove_modern)
    parquet = SCALAR["OPEN"](output)
    for i, expected in enumerate(GROUPS):
        assert frames(output, i) == frames(wire, i)
        assert SCALAR["READ"](parquet, i) == expected
    return output


def corruptions(wires, lib):
    group, _, page = TARGET
    v1, v2 = (wires[f"v{v}_ns_UTC"] for v in (1, 2))
    optional_v1 = produce(pa.field("ticks", pa.timestamp("ns", "UTC")), GROUPS, "1.0")
    _, optional_header, _, optional_body = frames(optional_v1, group)[page]
    assert optional_header[5][1][1] == frames(v1, group)[page][1][5][1][1]
    _, v2_header, _, v2_body = frames(v2, group)[page]
    assert EDIT["resolved"](v2_header) and EDIT["level_size"](v2_header) == 0
    literal = LZ4["reference_decode"](lib, v2_body, v2_header[2][1])
    assert literal is not None and len(literal) == v2_header[2][1]

    def expanded_size(header, body):
        header[2] = TType.I32, header[2][1] + 1
        return EDIT["encode"](header, body)

    def v1_optional_levels(header, body):
        header[2] = optional_header[2]
        return EDIT["encode"](header, optional_body)

    def v2_nulls(header, body):
        header[8][1][2] = TType.I32, 1
        return EDIT["encode"](header, body)

    def v2_definitions(header, body):
        header[8][1][5] = TType.I32, 1
        header[2] = TType.I32, header[2][1] + 1
        return EDIT["encode"](header, b"\0" + body)

    def v2_level_extent(header, body):
        header[8][1][5] = TType.I32, len(body) + 1
        return EDIT["encode"](header, body)

    def v2_literal_extent(header, body):
        header[8][1][7] = TType.BOOL, False
        return expanded_size(header, literal)

    def v2_literal_short(header, body):
        header[8][1][7] = TType.BOOL, False
        header[2] = TType.I32, len(literal) - 1
        return EDIT["encode"](header, literal[:-1])

    def bad_crc(header, body):
        return EDIT["encode"](header, body[:-1] + bytes([body[-1] ^ 1]), crc=False)

    changes = [
        ("v1_extent", v1, expanded_size),
        ("v1_tail", v1, lambda h, b: EDIT["encode"](h, b + b"\0")),
        ("v1_optional_levels", v1, v1_optional_levels),
        ("v2_extent", v2, expanded_size),
        ("v2_nulls", v2, v2_nulls),
        ("v2_definitions", v2, v2_definitions),
        ("v2_level_extent", v2, v2_level_extent),
        ("v2_literal_extent", v2, v2_literal_extent),
        ("v2_literal_short", v2, v2_literal_short),
        ("v2_crc", v2, bad_crc),
    ]
    evidence = []
    for name, original, edit in changes:
        wire = EDIT["replace_page"](original, TARGET, edit)
        for earlier in range(group):
            assert [body for _, _, _, body in frames(wire, earlier)] == [
                body for _, _, _, body in frames(original, earlier)]
        assert frames(wire, group)[0][3] == frames(original, group)[0][3]
        offset, header, _, body = frames(wire, group)[page]
        if name not in {"v2_level_extent", "v2_literal_extent"}:
            evidence.append(offset)
        wires[name] = wire
    evidence.extend((header[4][1] % 2**32, zlib.crc32(body)))
    return evidence


def fixtures(lib):
    wires, positives = {}, {}
    for unit in ("ms", "us", "ns"):
        for zone in (None, "UTC"):
            field = pa.field("ticks", pa.timestamp(unit, zone), nullable=False)
            for number, tag in ((1, 0), (2, 3)):
                name = f"v{number}_{unit}_{zone or 'local'}"
                wire = produce(field, GROUPS, f"{number}.0")
                captured = inspect(wire, field, GROUPS, lib)
                assert len(captured[-1]) > TARGET[-1]
                headers = [header for pages in captured for _, header, _, _ in pages]
                assert all(header[1][1] == tag for header in headers)
                if number == 2:
                    assert any(EDIT["resolved"](header) for header in headers)
                    assert any(not EDIT["resolved"](header) and header[3][1] > 0 for header in headers)
                wires[name], positives[name] = wire, (field, GROUPS)

    field = pa.field("ticks", pa.timestamp("ns"), nullable=False)
    wires["schema_only"] = produce(field, [], "2.0")
    parquet = SCALAR["OPEN"](wires["schema_only"])
    assert parquet.num_row_groups == 0 and parquet.schema_arrow.field(1).equals(field)
    positives["schema_only"] = field, []
    wires["optional"] = produce(field.with_nullable(True), GROUPS, "2.0")
    wires["optional_schema_only"] = produce(field.with_nullable(True), [], "2.0")
    wires["converted_only"] = converted_only(wires["v1_us_UTC"])
    evidence = corruptions(wires, lib)
    return wires, positives, evidence


def main():
    assert platform.python_implementation() == "CPython" and platform.python_version() == "3.13.5"
    assert pa.__version__ == "26.0.1" and version("thrift") == "0.25.0"
    with TemporaryDirectory(prefix="parquet-timestamp-required-lz4-") as temporary:
        directory = Path(temporary)
        wires, positives, evidence = fixtures(LZ4["build_reference"](directory))
        hashes = {name: sha256(wire).hexdigest() for name, wire in wires.items()}
        assert hashes == json.loads((HERE / "fixtures.json").read_text()), hashes
        for name, wire in wires.items():
            (directory / f"{name}.parquet").write_bytes(wire)
        subprocess.run(
            [ROOT / ".lake/build/bin/parquet-timestamp-required-lz4-regression",
             str(directory), *map(str, evidence)],
            cwd=ROOT, check=True,
        )
        assert {output.stem for output in directory.glob("*.arrows")} == set(positives)
        for name, (field, groups) in positives.items():
            SCALAR["VERIFY_IPC"]((directory / f"{name}.arrows").read_bytes(), field, groups)


if __name__ == "__main__":
    main()
