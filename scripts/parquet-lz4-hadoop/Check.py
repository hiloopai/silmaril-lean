"""Check the legacy Parquet LZ4 (codec 5) profile against independent files.

Usage: Check.py PARQUET_TESTING_DATA_DIR

The directory is `data/` of apache/parquet-testing at
c2530e407a50ccd9ccefa7292d45c88582c48865. For every data and dictionary page
the script splits the stored payload into frames of the `Lz4Hadoop.Frames`
profile: big-endian 32-bit decompressed size 0 < u < 2^31, big-endian 32-bit
compressed size c < 2^31, then c bytes. It decodes each block with python-lz4 (the LZ4 C
library) to exactly u bytes and requires exact consumption and the page's
uncompressed size. Expected results:
- hadoop_lz4_compressed.parquet and hadoop_lz4_compressed_larger.parquet
  (parquet-mr): every page in the profile; one page of the larger file has
  three frames;
- non_hadoop_lz4_compressed.parquet (parquet-cpp): no page in the profile.
  These are bare raw blocks, which only Arrow's compatibility fallback reads.
It also checks that the Lean vectors in
Silmaril/Formats/Compression/Lz4Hadoop/Vectors.lean are the exact payloads of
the c1 and v11 dictionary pages and the c0 V1 data page, and that PyArrow reads all three files.
"""

from hashlib import sha256
from importlib.metadata import version
from pathlib import Path
import struct
import sys

import lz4.block
import pyarrow.parquet as pq
from thrift.protocol.TCompactProtocol import TCompactProtocol
from thrift.transport.TTransport import TMemoryBuffer

assert version("pyarrow") == "26.0.1"
assert version("thrift") == "0.25.0"
assert version("lz4") == "4.4.4"

FILES = {
    "hadoop_lz4_compressed.parquet": ("b43a31978e5c28c251523ab4610989881175c5ea84c8e533c22286c0f193a77a", True),
    "hadoop_lz4_compressed_larger.parquet": ("561120a3094ee4513ba619b518c7a6093fe4e38398219ad172fb75373c3360b8", True),
    "non_hadoop_lz4_compressed.parquet": ("32fd9bbeffcad29dbefa73f46d0a88d0abd220ad6eeb80e5090ad8fa20d2b901", False),
}
VECTORS = {
    ("c1", 2): "0000000e0000000fe00300000061626303000000646566",
    ("v11", 2): "000000180000001611000100404540cdcc0100a01e400000000000104540",
    ("c0", 0): "00000003000000043001030c",
}


def page_header(buffer):
    transport = TMemoryBuffer(buffer)
    protocol = TCompactProtocol(transport)
    protocol.readString = protocol.readBinary
    fields = {}
    protocol.readStructBegin()
    while True:
        _, ftype, fid = protocol.readFieldBegin()
        if ftype == 0:
            break
        if fid in (1, 2, 3):
            fields[fid] = protocol.readI32()
        else:
            protocol.skip(ftype)
        protocol.readFieldEnd()
    protocol.readStructEnd()
    return fields, transport.cstringio_buf.tell()


def frames(body, uncompressed):
    out, index, sizes = b"", 0, []
    while index < len(body):
        if len(body) - index < 8:
            return None
        size, length = struct.unpack(">II", body[index:index + 8])
        index += 8
        if size == 0 or size >= 2 ** 31 or length >= 2 ** 31 or len(body) - index < length:
            return None
        try:
            block = lz4.block.decompress(body[index:index + length], uncompressed_size=size)
        except Exception:
            return None
        if len(block) != size:
            return None
        out += block
        index += length
        sizes.append((size, length))
    return sizes if len(out) == uncompressed else None


directory = Path(sys.argv[1])
seen = {}
found = set()
for name, (digest, hadoop) in FILES.items():
    data = (directory / name).read_bytes()
    assert sha256(data).hexdigest() == digest, name
    file = pq.ParquetFile(directory / name)
    file.read(use_threads=False)
    for group in range(file.metadata.num_row_groups):
        for column in range(file.metadata.num_columns):
            chunk = file.metadata.row_group(group).column(column)
            start = chunk.dictionary_page_offset if chunk.has_dictionary_page and chunk.dictionary_page_offset \
                else chunk.data_page_offset
            position, stop = start, start + chunk.total_compressed_size
            while position < stop:
                fields, size = page_header(data[position:stop])
                body = data[position + size:position + size + fields[3]]
                split = frames(body, fields[2])
                assert (split is not None) == hadoop, (name, chunk.path_in_schema, fields)
                if hadoop:
                    seen.setdefault(name, []).append(len(split))
                    key = (chunk.path_in_schema, fields[1])
                    if name == "hadoop_lz4_compressed.parquet" and key in VECTORS:
                        assert body.hex() == VECTORS[key], key
                        found.add(key)
                position += size + fields[3]
assert max(seen["hadoop_lz4_compressed_larger.parquet"]) == 3
assert all(k in found for k in VECTORS), found
print("codec-5 profile: parquet-mr pages are single-chunk Hadoop frames (up to 3 per page);",
      "parquet-cpp pages need the raw fallback; Lean vectors match")
