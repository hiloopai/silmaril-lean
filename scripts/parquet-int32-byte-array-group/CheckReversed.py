"""Check the checked-in reversed-schema bytes with pinned PyArrow."""

from hashlib import sha256
from importlib.metadata import version
from pathlib import Path
import filecmp
import shutil
import tempfile

import pyarrow.parquet as pq

assert version("pyarrow") == "26.0.1"

root = Path(__file__).resolve().parents[2]
fixture = root / "data/parquet-plain-byte-array-file/reversed-plain-v1.parquet"
expected = "fbe890056b2ead559b1e35bd7d2ea8d61af80562d795270d1ebcd1d1aedcc168"

with tempfile.TemporaryDirectory() as directory:
    candidate = Path(directory) / fixture.name
    shutil.copyfile(fixture, candidate)
    assert filecmp.cmp(candidate, fixture, shallow=False)
    assert sha256(candidate.read_bytes()).hexdigest() == expected
    parquet = pq.ParquetFile(candidate)
    assert parquet.schema.column(0).name == "payload"
    assert parquet.schema.column(1).name == "ordinal"
    assert parquet.schema.column(0).physical_type == "BYTE_ARRAY"
    assert parquet.schema.column(1).physical_type == "INT32"

print(f"reversed fixture cmp and SHA-256 verified: {expected}")
