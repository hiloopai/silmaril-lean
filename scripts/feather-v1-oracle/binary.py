"""Regenerate and reopen the Feather V1 BINARY fixture.

PyArrow 26.0.1 `write_feather(..., version=1)` writes a BINARY column in the
UTF8 layout: validity bitmap, 32-bit offsets, then the data bytes. The values
cover invalid UTF-8, an empty value next to a null, an embedded NUL byte and a
valid UTF-8 sequence. The check requires identical bytes, that PyArrow reopens
the same values, and the exact offsets and data buffers.
"""
from pathlib import Path
import hashlib, json, struct, tempfile, warnings

OUT = Path(__file__).resolve().parents[2] / "tests/formats/feather-v1/binary.feather"
VALUES = [b"\xff\xfe", b"", None, b"a\x00b", b"\xc3\xa9"]


def main():
    import pyarrow as pa
    import pyarrow.feather as feather
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    table = pa.table({"blob": pa.array(VALUES, pa.binary())})
    with warnings.catch_warnings(), tempfile.TemporaryDirectory() as scratch:
        warnings.simplefilter("ignore", DeprecationWarning)
        path = Path(scratch) / "binary.feather"
        feather.write_feather(table, path, version=1)
        written = path.read_bytes()
        reopened = feather.read_table(path)
    assert reopened.schema == table.schema
    assert reopened.column("blob").to_pylist() == VALUES
    # Column buffers from offset 8: bitmap (8), offsets (24), data (8).
    assert written[8] == 0x1B
    assert struct.unpack_from("<6i", written, 16) == (0, 2, 2, 2, 5, 7)
    assert written[40:47] == b"\xff\xfea\x00b\xc3\xa9"
    assert written == OUT.read_bytes(), "the pinned fixture differs from the writer output"
    print(json.dumps({"file": OUT.name, "bytes": len(written),
                      "sha256": hashlib.sha256(written).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
