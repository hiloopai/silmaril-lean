# Legacy Parquet LZ4 (codec 5)

parquet-format `Compression.md` at
[`04d56f29`](https://github.com/apache/parquet-format/blob/04d56f291ff963e98bc37ab8100e2fc133ff583c/Compression.md#lz4)
calls codec 5 deprecated: "loosely based on the LZ4 compression algorithm, but
with an additional undocumented framing scheme" from the Hadoop compression
library. The byte layout below is therefore taken from the reference
implementations, not from the specification.

## Sources

- **Hadoop.** [`BlockDecompressorStream`](https://github.com/apache/hadoop/blob/rel/release-3.3.6/hadoop-common-project/hadoop-common/src/main/java/org/apache/hadoop/io/compress/BlockDecompressorStream.java)
  (release 3.3.6, SHA-256 `706b229eaf4a365836054b22a6209efa2bfbbef3d083fe1fc5682ded16a070c1`)
  works as follows:
  - Each block starts with a big-endian 32-bit original size.
  - One or more chunks follow, each a big-endian 32-bit compressed length and
    then that many bytes. Chunks are read until the block's output reaches the
    original size.
  - An original size of 0 ends the stream.
  - Both fields are read by `rawReadInt` as a signed Java `int`, and the chunk
    length is documented as "always non-negative". A field with its top bit set
    is negative and is not read as a Hadoop block.
  - Operational limit: [`Lz4Decompressor`](https://github.com/apache/hadoop/blob/rel/release-3.3.6/hadoop-common-project/hadoop-common/src/main/java/org/apache/hadoop/io/compress/lz4/Lz4Decompressor.java)
    (SHA-256 `37d7390a31325caf1879524a65850cacd6e3ef8a154f20229336d13f51ebb660`)
    copies each chunk into direct buffers of `io.compression.codec.lz4.buffersize`.
    The default is 256 KiB
    ([`CommonConfigurationKeys`](https://github.com/apache/hadoop/blob/rel/release-3.3.6/hadoop-common-project/hadoop-common/src/main/java/org/apache/hadoop/fs/CommonConfigurationKeys.java),
    SHA-256 `fc687f8dfdaa0be7c53b181abab35e98644f140bba6569112aa88b27a227e282`).
    A block whose compressed or decompressed size exceeds it cannot be decoded
    under that configuration.
- **Arrow C++.** [`Lz4HadoopCodec`](https://github.com/apache/arrow/blob/apache-arrow-26.0.1/cpp/src/arrow/util/compression_lz4.cc)
  (`apache-arrow-26.0.1`, SHA-256 `29b5749741c7994f573d3f9ca5865e85d2c7394249d1d8e726d843638dcfae54`)
  is what Arrow's Parquet reader uses for footer codec 5. Footer codec 7 maps
  to plain LZ4 instead.
  - `TryDecompressHadoop` reads frames while at least 8 bytes remain. Each frame
    is a big-endian decompressed size, a big-endian compressed size, and one
    raw LZ4 block decoded on its own to exactly that size.
  - It requires the frames to consume the slice exactly; empty input decodes
    to nothing.
  - If that fails, it falls back to decoding the whole slice as one raw LZ4
    block, which is what older parquet-cpp versions wrote.
  - The fields are `uint32`, but `Lz4Codec::Decompress` passes the compressed
    size and the remaining output-buffer length to `LZ4_decompress_safe`
    through `static_cast<int>`. A compressed size of `2^31` or more therefore
    fails.
  - The writer emits exactly one frame.
- **The LZ4 frame format** (`LZ4F`, magic `04 22 4D 18`) is not involved.

## Profile

[`Lz4Hadoop.Frames`](../../../Silmaril/Formats/Compression/Lz4Hadoop/Defs.lean)
is zero or more frames, each one single-chunk Hadoop block:

- a big-endian 4-byte decompressed size `u` with `0 < u < 2^31`;
- a big-endian 4-byte compressed size `c` with `c < 2^31`, so both fields are
  non-negative signed 32-bit integers, the domain of both readers;
- exactly `c` bytes satisfying the existing spec-backed `Lz4Raw.Wire` grammar,
  which denote exactly `u` bytes from empty history under `Lz4Raw.Denotes`.

The output is the concatenation, and the frames consume the slice exactly.

This is a layout statement: within these bounds the pinned Hadoop and Arrow
readers parse the same frames and assign the same output. It is not a claim
that every such stream is accepted by every run of those readers. Hadoop's
configured LZ4 buffer size and Arrow's `int` output-buffer length are
operational resource bounds, outside the format. Cross-reader acceptance is
established for the pinned parquet-testing fixtures below, not universally.

The profile excludes:

- `u = 0`, which Hadoop treats as end of stream;
- size fields with the top bit set;
- multi-chunk Hadoop blocks, which Arrow misparses;
- Arrow's raw-block fallback.

Codec 5 is not aliased to codec 7: LZ4_RAW is one unframed raw block.

`Lz4Hadoop.decode budget` reads the profile under a separate output budget.
`decode_eq_ok_iff` proves it sound and complete.

## Evidence

[`Lz4Hadoop.Examples`](../../../Silmaril/Formats/Compression/Lz4Hadoop/Examples.lean)
kernel-checks `Frames` for the exact `c1` and `v11` dictionary-page payloads of
apache/parquet-testing `data/hadoop_lz4_compressed.parquet` (parquet-mr 1.10.1,
commit `c2530e407a50ccd9ccefa7292d45c88582c48865`), and for their two-frame
concatenation. The `v11` block contains a match.

[`Check.py`](../../../scripts/parquet-lz4-hadoop/Check.py) runs over that
repository's `data/` directory with PyArrow 26.0.1, Thrift 0.25.0 and
python-lz4 4.4.4. It checks:

- every parquet-mr page in `hadoop_lz4_compressed.parquet` and
  `hadoop_lz4_compressed_larger.parquet` is in the profile, and one 400000-byte
  page is three frames;
- no parquet-cpp page of `non_hadoop_lz4_compressed.parquet` is: those are bare
  raw blocks that only the fallback reads;
- the Lean vectors are the exact payloads.
