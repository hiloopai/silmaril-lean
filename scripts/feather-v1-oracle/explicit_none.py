"""Build a Feather V1 file whose Column tables store the union tag NONE explicitly.

PyArrow elides default-valued FlatBuffers fields, so `metadata_type = NONE` (0)
never appears in its V1 output. This script builds the same two-column INT32
table as `two-int32.feather` with the reference `flatbuffers` Python builder
and `ForceDefaults(True)`, so every scalar slot is stored, including each
column's `metadata_type = 0`. The `metadata` union value slot is left absent.

* The column data (bytes 8-23) are copied verbatim from `two-int32.feather`,
  which PyArrow 26.0.1 wrote.
* The metadata follows the pinned Arrow 0.16.0 `feather.fbs`: `CTable`
  (description, num_rows, columns, version, metadata), `Column` (name, values,
  metadata_type, metadata, user_metadata) and `PrimitiveArray` (type, encoding,
  offset, length, null_count, total_bytes).
* PyArrow 26.0.1 must reopen the result as the original table.
"""
from pathlib import Path
import hashlib, json, struct, tempfile, warnings

FOLDER = Path(__file__).resolve().parents[2] / "tests/formats/feather-v1"
OUT = FOLDER / "explicit-none.feather"


def metadata_bytes():
    import flatbuffers
    builder = flatbuffers.Builder(0)
    builder.ForceDefaults(True)
    columns = []
    for name, offset in (("a", 8), ("b", 16)):
        label = builder.CreateString(name)
        builder.StartObject(6)
        builder.PrependUint8Slot(0, 3, 0)        # type = INT32
        builder.PrependUint8Slot(1, 0, 0)        # encoding = PLAIN
        builder.PrependInt64Slot(2, offset, 0)   # offset
        builder.PrependInt64Slot(3, 2, 0)        # length
        builder.PrependInt64Slot(4, 0, 0)        # null_count
        builder.PrependInt64Slot(5, 8, 0)        # total_bytes
        values = builder.EndObject()
        builder.StartObject(5)
        builder.PrependUOffsetTRelativeSlot(0, label, 0)
        builder.PrependUOffsetTRelativeSlot(1, values, 0)
        builder.PrependUint8Slot(2, 0, 0)        # metadata_type = NONE, stored
        columns.append(builder.EndObject())
    builder.StartVector(4, len(columns), 4)
    for column in reversed(columns):
        builder.PrependUOffsetTRelative(column)
    vector = builder.EndVector()
    builder.StartObject(5)
    builder.PrependInt64Slot(1, 2, 0)            # num_rows
    builder.PrependUOffsetTRelativeSlot(2, vector, 0)
    builder.PrependInt32Slot(3, 2, 0)            # version
    builder.Finish(builder.EndObject())
    return bytes(builder.Output())


def main():
    import pyarrow as pa
    import pyarrow.feather as feather
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    source = (FOLDER / "two-int32.feather").read_bytes()
    data = source[:24]
    metadata = metadata_bytes()
    built = data + metadata + struct.pack("<I", len(metadata)) + b"FEA1"
    expected = pa.table({"a": pa.array([1, 2], pa.int32()), "b": pa.array([3, 4], pa.int32())})
    with warnings.catch_warnings(), tempfile.TemporaryDirectory() as scratch:
        warnings.simplefilter("ignore", DeprecationWarning)
        path = Path(scratch) / "explicit-none.feather"
        path.write_bytes(built)
        assert feather.read_table(path).equals(expected)
    if OUT.exists():
        assert OUT.read_bytes() == built, "the pinned fixture differs from the builder output"
    else:
        OUT.write_bytes(built)
    print(json.dumps({"file": OUT.name, "bytes": len(built), "metadataLength": len(metadata),
                      "sha256": hashlib.sha256(built).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
