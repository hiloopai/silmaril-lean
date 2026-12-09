"""Regenerate and reopen the Feather V1 mixed fixed/variable-width fixture.

PyArrow 26.0.1 `write_feather(..., version=1)` writes an INT16, a BOOL, a
LARGE_UTF8, a DOUBLE and a BINARY column, each with one null, contiguously
from offset 8 in schema order. The check requires identical bytes, that PyArrow
reopens an equal table, and the column offsets and sizes.
"""
from pathlib import Path
import hashlib, json, struct, tempfile, warnings

OUT = Path(__file__).resolve().parents[2] / "tests/formats/feather-v1/mixed.feather"


def main():
    import pyarrow as pa
    import pyarrow.feather as feather
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    table = pa.table({
        "n": pa.array([-32768, None, 7, -1], pa.int16()),
        "flag": pa.array([True, None, False, True], pa.bool_()),
        "s": pa.array(["é", None, "", "a\x00"], pa.large_utf8()),
        "x": pa.array([-0.0, 2.5, None, float("inf")], pa.float64()),
        "b": pa.array([b"\xff", None, b"", b"\x00\x01"], pa.binary()),
    })
    with warnings.catch_warnings(), tempfile.TemporaryDirectory() as scratch:
        warnings.simplefilter("ignore", DeprecationWarning)
        path = Path(scratch) / "mixed.feather"
        feather.write_feather(table, path, version=1)
        written = path.read_bytes()
        reopened = feather.read_table(path)
    assert reopened.equals(table)
    # Column spans: n 8-23, flag 24-39, s 40-95, x 96-135, b 136-175.
    assert struct.unpack_from("<5q", written, 48) == (0, 2, 2, 2, 4)
    assert struct.unpack_from("<5i", written, 144) == (0, 1, 1, 1, 3)
    assert struct.unpack_from("<I", written, len(written) - 8)[0] == len(written) - 8 - 176
    assert written == OUT.read_bytes(), "the pinned fixture differs from the writer output"
    print(json.dumps({"file": OUT.name, "bytes": len(written),
                      "sha256": hashlib.sha256(written).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
