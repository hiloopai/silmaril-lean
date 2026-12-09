"""Regenerate and reopen the Feather V1 BOOL / FLOAT / DOUBLE fixture.

PyArrow 26.0.1 `write_feather(..., version=1)` writes a bit-packed BOOL column
(validity bitmap, then values bitmap), and FLOAT and DOUBLE columns whose
values are exact IEEE 754 bit patterns, including -0.0, NaN payloads and the
infinities. The check requires identical bytes, that PyArrow reopens the
table, and that the bit patterns survive.
"""
from pathlib import Path
import hashlib, json, tempfile, warnings

OUT = Path(__file__).resolve().parents[2] / "tests/formats/feather-v1/bool-float.feather"
F32 = [0x80000000, 0x3FC00000, 0x7FC00001, 0x7F800000, 0]
F64 = [0x8000000000000000, 0xC002000000000000, 0xFFF8000000000123, 0xFFF0000000000000, 0]


def main():
    import numpy as np
    import pyarrow as pa
    import pyarrow.feather as feather
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    f32 = np.array(F32, dtype=np.uint32).view(np.float32)
    f64 = np.array(F64, dtype=np.uint64).view(np.float64)
    table = pa.table({
        "flag": pa.array([True, False, None, True, True], pa.bool_()),
        "f32": pa.array(f32, mask=np.array([False, False, False, False, True])),
        "f64": pa.array(f64, mask=np.array([False, True, False, False, False])),
    })
    with warnings.catch_warnings(), tempfile.TemporaryDirectory() as scratch:
        warnings.simplefilter("ignore", DeprecationWarning)
        path = Path(scratch) / "bool-float.feather"
        feather.write_feather(table, path, version=1)
        written = path.read_bytes()
        reopened = feather.read_table(path)
    assert reopened.schema == table.schema
    assert reopened.column("flag").to_pylist() == [True, False, None, True, True]
    bits32 = np.frombuffer(reopened.column("f32").chunk(0).buffers()[1], dtype=np.uint32)[:5]
    bits64 = np.frombuffer(reopened.column("f64").chunk(0).buffers()[1], dtype=np.uint64)[:5]
    assert list(bits32[:4]) == F32[:4]
    assert [bits64[0]] + list(bits64[2:]) == [F64[0]] + F64[2:]
    assert written == OUT.read_bytes(), "the pinned fixture differs from the writer output"
    print(json.dumps({"file": OUT.name, "bytes": len(written),
                      "sha256": hashlib.sha256(written).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
