"""Regenerate and reopen the Feather V1 CATEGORY fixtures.

PyArrow 26.0.1 `write_feather(..., version=1)` writes a dictionary-encoded
column as a CATEGORY column: the indices with their own integer type, then the
utf8 levels.
"""
from pathlib import Path
import hashlib, json, tempfile, warnings

FOLDER = Path(__file__).resolve().parents[2] / "tests/formats/feather-v1"


def write(feather, table, name):
    with warnings.catch_warnings(), tempfile.TemporaryDirectory() as scratch:
        warnings.simplefilter("ignore", DeprecationWarning)
        path = Path(scratch) / name
        feather.write_feather(table, path, version=1)
        written = path.read_bytes()
        reopened = feather.read_table(path)
    assert reopened.to_pylist() == table.to_pylist()
    assert written == (FOLDER / name).read_bytes(), f"{name} differs from the writer output"
    return written, reopened


def main():
    import pyarrow as pa
    import pyarrow.feather as feather
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    report = []
    table = pa.table({"level": pa.array(["low", "high", None, "low", "mid"]).dictionary_encode()})
    written, reopened = write(feather, table, "category-utf8.feather")
    chunk = reopened.column("level").chunk(0)
    assert chunk.indices.to_pylist() == [0, 1, None, 0, 2]
    assert chunk.dictionary.to_pylist() == ["low", "high", "mid"] and not chunk.type.ordered
    report.append(("category-utf8.feather", written))
    level = pa.DictionaryArray.from_arrays(pa.array([0, 1, None, 0, 2], pa.int8()),
                                           pa.array(["low", "high", "mid"]))
    wide = pa.DictionaryArray.from_arrays(pa.array([2, None, 1, 0, 2], pa.int64()),
                                          pa.array(["p", "q", "r"]), ordered=True)
    table = pa.table({"level": pa.chunked_array([level]), "wide": pa.chunked_array([wide])})
    written, reopened = write(feather, table, "category-widths.feather")
    assert reopened.schema.field("level").type.index_type == pa.int8()
    assert reopened.schema.field("wide").type.index_type == pa.int64()
    assert reopened.schema.field("wide").type.ordered
    report.append(("category-widths.feather", written))
    print(json.dumps([{"file": name, "bytes": len(data),
                       "sha256": hashlib.sha256(data).hexdigest()} for name, data in report],
                     indent=2))


if __name__ == "__main__":
    main()
