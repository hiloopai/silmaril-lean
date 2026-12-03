"""Generate and independently reopen a pinned Feather V2 fixture."""
from pathlib import Path
import hashlib, json

OUT = Path(__file__).resolve().parents[2] / "tests/formats/feather-v2"
OUT.mkdir(parents=True, exist_ok=True)

def main():
    import pyarrow as pa
    import pyarrow.feather as feather
    assert pa.__version__ == pa.cpp_build_info.version == "26.0.1"
    table = pa.table({"n": pa.array([1, None, -7, 2147483647], type=pa.int32()),
                      "text": pa.array(["one", "", None, "é"], type=pa.string())})
    path = OUT / "flat-uncompressed.feather"
    feather.write_feather(table, path, compression="uncompressed", version=2)
    reopened = feather.read_table(path)
    assert reopened.schema == table.schema
    assert reopened.to_pylist() == table.to_pylist()
    print(json.dumps({"pyarrow": pa.__version__, "writer": "pyarrow.feather.write_feather",
                      "version": 2, "compression": "uncompressed", "bytes": path.stat().st_size,
                      "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}, indent=2))

if __name__ == "__main__":
    main()
