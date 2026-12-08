"""Regenerate and reopen the Feather V1 temporal fixture.

PyArrow 26.0.1 `write_feather(..., version=1)` writes timestamp columns as
INT64 with TimestampMetadata, date32 as INT32 with DateMetadata and time32 as
INT32 with TimeMetadata, next to a LARGE_UTF8 column. (date64, time64 and
duration are refused in V1.) The check requires identical bytes, that PyArrow
reopens an equal table with the same temporal types, and the stored integers.
"""
from pathlib import Path
import hashlib, json, struct, tempfile, warnings

OUT = Path(__file__).resolve().parents[2] / "tests/formats/feather-v1/temporal.feather"


def main():
    import pyarrow as pa
    import pyarrow.feather as feather
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    table = pa.table({
        "at": pa.array([-1, None, 1700000000123456789], pa.timestamp("ns", "UTC")),
        "naive": pa.array([0, 86400, None], pa.timestamp("s")),
        "day": pa.array([-719162, None, 19000], pa.date32()),
        "clock": pa.array([0, 86399999, None], pa.time32("ms")),
        "note": pa.array(["x", None, ""], pa.large_utf8()),
    })
    with warnings.catch_warnings(), tempfile.TemporaryDirectory() as scratch:
        warnings.simplefilter("ignore", DeprecationWarning)
        path = Path(scratch) / "temporal.feather"
        feather.write_feather(table, path, version=1)
        written = path.read_bytes()
        reopened = feather.read_table(path)
    assert reopened.equals(table) and reopened.schema == table.schema
    # Stored integers: at 16-39, naive 48-71, day 80-91, clock 104-115.
    assert struct.unpack_from("<3q", written, 16) == (-1, 0, 1700000000123456789)
    assert struct.unpack_from("<2q", written, 48) == (0, 86400)
    assert struct.unpack_from("<3i", written, 80)[0::2] == (-719162, 19000)
    assert struct.unpack_from("<2i", written, 104) == (0, 86399999)
    assert written == OUT.read_bytes(), "the pinned fixture differs from the writer output"
    print(json.dumps({"file": OUT.name, "bytes": len(written),
                      "sha256": hashlib.sha256(written).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
