"""Regenerate and reopen the Feather V1 fixed-width integer fixture.

PyArrow 26.0.1 `write_feather(..., version=1)` writes seven PLAIN columns, one
per fixed-width integer type other than INT32. Each has one null and the
type's extreme values. The check requires identical bytes, that PyArrow
reopens the table, and that each column keeps its type.
"""
from pathlib import Path
import hashlib, json, tempfile, warnings

OUT = Path(__file__).resolve().parents[2] / "tests/formats/feather-v1/fixed-width.feather"


def main():
    import pyarrow as pa
    import pyarrow.feather as feather
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    table = pa.table({
        "i8": pa.array([-128, None, 127], pa.int8()),
        "i16": pa.array([-32768, 1, None], pa.int16()),
        "i64": pa.array([None, -2 ** 63, 2 ** 63 - 1], pa.int64()),
        "u8": pa.array([0, 255, None], pa.uint8()),
        "u16": pa.array([65535, None, 1], pa.uint16()),
        "u32": pa.array([2 ** 32 - 1, 0, None], pa.uint32()),
        "u64": pa.array([None, 2 ** 64 - 1, 1], pa.uint64()),
    })
    with warnings.catch_warnings(), tempfile.TemporaryDirectory() as scratch:
        warnings.simplefilter("ignore", DeprecationWarning)
        path = Path(scratch) / "fixed-width.feather"
        feather.write_feather(table, path, version=1)
        written = path.read_bytes()
        assert feather.read_table(path).equals(table)
    assert written == OUT.read_bytes(), "the pinned fixture differs from the writer output"
    print(json.dumps({"file": OUT.name, "bytes": len(written),
                      "sha256": hashlib.sha256(written).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
