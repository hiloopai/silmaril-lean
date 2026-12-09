"""Generate the flat REQUIRED V2 PLAIN INT32 multi-page GZIP fixture.

Run with the pinned PyArrow (26.0.1) in an isolated interpreter:
    python -I scripts/parquet-required-v2-int32/generate.py data/parquet-required-v2-int32
"""
import hashlib
import os
import sys

import pyarrow as pa
import pyarrow.parquet as pq

out = sys.argv[1]
os.makedirs(out, exist_ok=True)
path = os.path.join(out, "required-v2-int32-gzip.parquet")
schema = pa.schema([pa.field("x", pa.int32(), nullable=False)])
table = pa.table({"x": pa.array([1, -1, 2, -2, 3, -3], pa.int32())}, schema=schema)
pq.write_table(
    table, path, version="2.6", data_page_version="2.0", use_dictionary=False,
    column_encoding={"x": "PLAIN"}, compression="gzip", write_batch_size=2,
    data_page_size=1, write_statistics=False, write_page_index=False,
    store_schema=False, row_group_size=6,
)
data = open(path, "rb").read()
meta = pq.ParquetFile(path).metadata
column = meta.row_group(0).column(0)
start = column.dictionary_page_offset or column.data_page_offset
print("bytes", len(data), "sha256", hashlib.sha256(data).hexdigest())
print("pyarrow", pa.__version__, "rows", meta.num_rows, "groups", meta.num_row_groups)
print("chunk", start, start + column.total_compressed_size, "codec", column.compression,
      "encodings", column.encodings, "has_dict", column.has_dictionary_page)
