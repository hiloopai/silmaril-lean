"""Regenerate and reopen the Feather V1 nullable Int32/Utf8 fixture.

PyArrow 26.0.1 `write_feather(..., version=1)` writes the legacy FEA1 file.
The check requires deterministic bytes and that PyArrow reopens the table.
"""
from pathlib import Path
import hashlib, json, tempfile, warnings

OUT = Path(__file__).resolve().parents[2] / "tests/formats/feather-v1/nullable-int32-utf8.feather"


def main():
    import pyarrow as pa
    import pyarrow.feather as feather
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    table = pa.table({"n": pa.array([1, None, -7, 2147483647], type=pa.int32()),
                      "text": pa.array(["one", "", None, "é"], type=pa.string())})
    with warnings.catch_warnings(), tempfile.TemporaryDirectory() as scratch:
        warnings.simplefilter("ignore", DeprecationWarning)
        path = Path(scratch) / "fixture.feather"
        feather.write_feather(table, path, version=1)
        written = path.read_bytes()
        assert feather.read_table(path).equals(table)
    assert written == OUT.read_bytes(), "the pinned fixture differs from the writer output"
    print(json.dumps({"file": OUT.name, "bytes": len(written),
                      "sha256": hashlib.sha256(written).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
