"""Regenerate and reopen the Feather V1 LARGE_UTF8 and LARGE_BINARY fixtures.

PyArrow 26.0.1 `write_feather(..., version=1)` writes both types with 64-bit
offsets: validity bitmap, `length + 1` little-endian int64 offsets, then the
data bytes, each padded to 8 bytes. The check requires identical bytes, that
PyArrow reopens the same values with the same types, and the exact offsets
and data.
"""
from pathlib import Path
import hashlib, json, struct, tempfile, warnings

DIR = Path(__file__).resolve().parents[2] / "tests/formats/feather-v1"
CASES = [
    ("large-utf8.feather", "text", "large_utf8",
     ["", None, "a\x00b", "é", "xyz"], 0x1D, (0, 0, 0, 3, 5, 8), b"a\x00b\xc3\xa9xyz"),
    ("large-binary.feather", "blob", "large_binary",
     [b"\xff\xfe", b"", None, b"a\x00b", b"\xc3\xa9"], 0x1B, (0, 2, 2, 2, 5, 7),
     b"\xff\xfea\x00b\xc3\xa9"),
]


def main():
    import pyarrow as pa
    import pyarrow.feather as feather
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    report = []
    for file, name, type_name, values, bitmap, offsets, data in CASES:
        table = pa.table({name: pa.array(values, getattr(pa, type_name)())})
        with warnings.catch_warnings(), tempfile.TemporaryDirectory() as scratch:
            warnings.simplefilter("ignore", DeprecationWarning)
            path = Path(scratch) / file
            feather.write_feather(table, path, version=1)
            written = path.read_bytes()
            reopened = feather.read_table(path)
        assert reopened.schema == table.schema
        assert reopened.column(name).to_pylist() == values
        # Column buffers from offset 8: bitmap (8), offsets (48), data (8).
        assert written[8] == bitmap
        assert struct.unpack_from("<6q", written, 16) == offsets
        assert written[64:64 + len(data)] == data
        assert written == (DIR / file).read_bytes(), f"{file} differs from the writer output"
        report.append({"file": file, "bytes": len(written),
                       "sha256": hashlib.sha256(written).hexdigest()})
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
