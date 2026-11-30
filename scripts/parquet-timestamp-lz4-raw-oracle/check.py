"""Compare checked TIMESTAMP Events to pinned original Parquet LZ4_RAW pages."""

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
SCALAR = runpy.run_path(str(HERE.parent / "parquet-timestamp-scalar-dispatch-oracle/check.py"))
EDIT = runpy.run_path(str(HERE.parent / "parquet-recursive-v2-snappy-oracle/check.py"))
LZ4 = runpy.run_path(str(HERE.parent / "lz4-raw-oracle/check.py"))
GROUPS = [
    [-(2**63), None, 2**63 - 1, -1, 0],
    [0x12345678ABCDEF03, None],
    [None] * 8,
    [7, 7, None, 7] * 100,
]
TARGET = (3, 1, 1)


def frames(wire, group):
    _, column = SCALAR["metadata"](wire, group)
    return list(SCALAR["FRAMES"](wire, *SCALAR["MIXED"]["column_extent"](column)))


def inspect(wire, field, groups, lib):
    """Read the original headers/levels independently and expand raw blocks with liblz4."""
    def expand(block, size):
        decoded = LZ4["reference_decode"](lib, block, size)
        assert decoded is not None and len(decoded) == size
        return decoded

    assert all(SCALAR["metadata"](wire, i)[1][4] == (TType.I32, 7) for i in range(len(groups)))
    page_groups = SCALAR["inspect"](wire, field, groups, [{0}] * len(groups),
                                    {0: lambda raw, _: raw, 7: expand})
    assert all(4 in header for pages in page_groups for _, header, _, _ in pages)
    return page_groups


def observation(field, groups):
    desc = f"schema|{field.name},{field.type.unit},{field.type.tz or ''},true"
    return "\n".join([desc] + [
        f"{len(group)}|" + ",".join("null" if tick is None else str(tick) for tick in group)
        for group in groups
    ])


def converted_micros(wire):
    thrift = SCALAR["THRIFT"]

    def remove_logical_type(footer):
        leaf = thrift["list_field"](footer, 2)[2]
        assert leaf[6] == (TType.I32, 10)
        assert leaf[10][1][8][1][1] == (TType.BOOL, True)
        del leaf[10]

    converted = thrift["rewrite_footer"](wire, remove_logical_type)
    parquet = SCALAR["OPEN"](converted)
    assert parquet.num_row_groups == len(GROUPS)
    for index, group in enumerate(GROUPS):
        _, column = SCALAR["metadata"](converted, index)
        assert column[4] == (TType.I32, 7)
        assert frames(converted, index) == frames(wire, index)
        assert SCALAR["READ"](parquet, index) == group
    return converted


def fixtures(lib):
    wires, observations = {}, {}
    produce = SCALAR["produce"]
    for unit, zone in (("ms", None), ("us", "UTC"), ("ns", None), ("ns", "UTC")):
        field = pa.field("ticks", pa.timestamp(unit, zone), nullable=True)
        for page_version, tag in (("1.0", 0), ("2.0", 3)):
            name = f"v{page_version[0]}_{unit}_{zone or 'local'}"
            wire = produce(field, GROUPS, page_version, "LZ4", checksum=True, encoding="PLAIN")
            captured = inspect(wire, field, GROUPS, lib)
            assert len(captured[-1]) > TARGET[-1]
            assert all(header[1][1] == tag for pages in captured for _, header, _, _ in pages)
            if tag == 3:
                assert any(EDIT["resolved"](header) for pages in captured for _, header, _, _ in pages)
                assert any(not EDIT["resolved"](header) and len(body) > EDIT["level_size"](header)
                           for pages in captured for _, header, _, body in pages)
            wires[name], observations[name] = wire, observation(field, GROUPS)

    wires["converted_only"] = converted_micros(wires["v1_us_UTC"])

    utc = pa.field("ticks", pa.timestamp("ns", "UTC"))
    wires["schema_only"] = produce(utc, [], "2.0", "LZ4", checksum=True, encoding="PLAIN")
    assert SCALAR["OPEN"](wires["schema_only"]).num_row_groups == 0
    observations["schema_only"] = observation(utc, [])
    required = utc.with_nullable(False)
    wires["required"] = produce(required, [[7]], "1.0", "LZ4", checksum=True, encoding="PLAIN")
    wires["other_codec"] = produce(utc, GROUPS[:1], "1.0", "SNAPPY", checksum=True, encoding="PLAIN")
    wires["other_encoding"] = produce(utc, GROUPS[:1], "2.0", "LZ4",
                                      checksum=True, encoding="DELTA_BINARY_PACKED")
    for name, unit in (("v1", "v1_ns_UTC"), ("v2", "v2_ns_UTC")):
        original = wires[unit]
        def damaged_crc(header, body):
            return EDIT["encode"](header, body[:-1] + bytes([body[-1] ^ 1]), crc=False)

        def wrong_expansion(header, body):
            header[2] = TType.I32, header[2][1] + 1
            return EDIT["encode"](header, body)

        def negative_size(header, body):
            header[2] = TType.I32, -1
            return EDIT["encode"](header, body)

        group, _, page = TARGET
        _, header, _, body = frames(original, group)[page]
        levels = 0 if name == "v1" else EDIT["level_size"](header)
        assert name == "v1" or EDIT["resolved"](header)
        assert LZ4["reference_decode"](lib, body[levels:] + b"\0", header[2][1] - levels) is None
        for kind, edit in (("crc", damaged_crc), ("extent", wrong_expansion),
                           ("tail", lambda h, b: EDIT["encode"](h, b + b"\0")),
                           ("negative", negative_size)):
            label = f"{name}_{kind}"
            wire = EDIT["replace_page"](original, TARGET, edit)
            for earlier in range(group):
                assert [body for _, _, _, body in frames(wire, earlier)] == [
                    body for _, _, _, body in frames(original, earlier)]
            wires[label], observations[label] = wire, observation(utc, GROUPS[:group])
    return wires, observations


def main():
    assert platform.python_implementation() == "CPython" and platform.python_version() == "3.13.5"
    assert pa.__version__ == "26.0.1" and version("thrift") == "0.25.0"
    with TemporaryDirectory(prefix="parquet-timestamp-lz4-raw-") as temporary:
        root = Path(temporary)
        wires, observations = fixtures(LZ4["build_reference"](root))
        hashes = {name: sha256(wire).hexdigest() for name, wire in wires.items()}
        assert hashes == json.loads((HERE / "fixtures.json").read_text()), hashes
        for name, wire in wires.items():
            (root / f"{name}.parquet").write_bytes(wire)
        for name, text in observations.items():
            (root / f"{name}.txt").write_text(text)
        evidence = []
        group, _, page = TARGET
        for page_version in ("v1", "v2"):
            offset, header, _, body = frames(wires[f"{page_version}_crc"], group)[page]
            evidence.extend((offset, header[4][1] % 2**32, zlib.crc32(body)))
            for edit in ("extent", "tail"):
                evidence.append(frames(wires[f"{page_version}_{edit}"], group)[page][0])
        subprocess.run(["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                        "--run", str(HERE / "Check.lean"), str(root), *map(str, evidence)],
                       cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
