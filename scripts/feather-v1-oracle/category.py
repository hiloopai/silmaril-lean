"""Regenerate and reopen the Feather V1 CATEGORY fixture.

PyArrow 26.0.1 `write_feather(..., version=1)` writes a dictionary-encoded
column as a CATEGORY column: int32 indices plus utf8 levels.
"""
from pathlib import Path
import hashlib, json, tempfile, warnings

OUT = Path(__file__).resolve().parents[2] / "tests/formats/feather-v1/category-utf8.feather"


def main():
    import pyarrow as pa
    import pyarrow.feather as feather
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    column = pa.array(["low", "high", None, "low", "mid"]).dictionary_encode()
    table = pa.table({"level": column})
    with warnings.catch_warnings(), tempfile.TemporaryDirectory() as scratch:
        warnings.simplefilter("ignore", DeprecationWarning)
        path = Path(scratch) / "fixture.feather"
        feather.write_feather(table, path, version=1)
        written = path.read_bytes()
        reopened = feather.read_table(path)
    chunk = reopened.column("level").chunk(0)
    assert reopened.to_pylist() == table.to_pylist()
    assert chunk.indices.to_pylist() == [0, 1, None, 0, 2]
    assert chunk.dictionary.to_pylist() == ["low", "high", "mid"]
    assert not chunk.type.ordered
    assert written == OUT.read_bytes(), "the pinned fixture differs from the writer output"
    print(json.dumps({"file": OUT.name, "bytes": len(written),
                      "sha256": hashlib.sha256(written).hexdigest()}, indent=2))


if __name__ == "__main__":
    main()
