"""Regenerate and reopen the Feather V1 mixed CATEGORY fixture.

PyArrow 26.0.1 `write_feather(..., version=1)` writes an INT64 column, a
CATEGORY column (int8 indices, then its utf8 levels buffer directly after
them) and a LARGE_BINARY column, each with one null, contiguously from offset
8. The check requires identical bytes, that PyArrow reopens an equal table,
and the indices, levels offsets and levels data.
"""
from pathlib import Path
import hashlib, json, struct, tempfile, warnings

OUT = Path(__file__).resolve().parents[2] / "tests/formats/feather-v1/mixed-category.feather"


def main():
    import pyarrow as pa
    import pyarrow.feather as feather
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    level = pa.DictionaryArray.from_arrays(
        pa.array([1, None, 0, 1], pa.int8()), pa.array(["lo", "hi"]))
    table = pa.table({
        "x": pa.array([3, -4, None, 2**63 - 1], pa.int64()),
        "level": level,
        "blob": pa.array([b"\x00", None, b"\xfe\xff", b""], pa.large_binary()),
    })
    with warnings.catch_warnings(), tempfile.TemporaryDirectory() as scratch:
        warnings.simplefilter("ignore", DeprecationWarning)
        path = Path(scratch) / "mixed-category.feather"
        feather.write_feather(table, path, version=1)
        written = path.read_bytes()
        reopened = feather.read_table(path)
    assert reopened.equals(table)
    # Spans: x 8-47, level indices 48-63, levels 64-87, blob 88-143.
    assert written[56] == 1 and written[58:60] == b"\x00\x01"
    assert struct.unpack_from("<3i", written, 64) == (0, 2, 4)
    assert written[80:84] == b"lohi"
    assert written == OUT.read_bytes(), "the pinned fixture differs from the writer output"
    print(json.dumps({"file": OUT.name, "bytes": len(written),
                      "sha256": hashlib.sha256(written).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
