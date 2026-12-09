module

public import Silmaril.Formats.Compression.Lz4Hadoop.Defs
public import Silmaril.Formats.Compression.Lz4Hadoop.Vectors
import Silmaril.Proofs.Formats.Compression.Lz4HadoopExamples

/-! Kernel-checked codec-5 page payloads written by an independent implementation.

`dictionaryC1` and `dictionaryV11` are the exact dictionary-page payloads of
columns `c1` and `v11` in `data/hadoop_lz4_compressed.parquet` from
apache/parquet-testing at `c2530e407a50ccd9ccefa7292d45c88582c48865` (SHA-256
`b43a3197…3a77a`). That file was written by `parquet-mr version 1.10.1` with the
Hadoop LZ4 codec. Each is one frame. `v11`'s block contains a match. The
expected outputs agree with python-lz4 4.4.4, which wraps the LZ4 C library,
and with PyArrow 26.0.1's reading of the file. The concatenation is a
two-frame stream, as in that repository's `hadoop_lz4_compressed_larger.parquet`,
whose 400000-byte page is three frames. -/

public section

namespace Silmaril.Formats.Compression.Lz4Hadoop

open Silmaril.Formats.Compression.Lz4Hadoop.Vectors

theorem parquetMr_c1 : Frames dictionaryC1 plainC1 :=
  Proofs.Formats.Compression.Lz4HadoopExamples.c1
theorem parquetMr_v11 : Frames dictionaryV11 plainV11 :=
  Proofs.Formats.Compression.Lz4HadoopExamples.v11
theorem parquetMr_twoFrames : Frames (dictionaryC1 ++ dictionaryV11) (plainC1 ++ plainV11) :=
  Proofs.Formats.Compression.Lz4HadoopExamples.twoFrames

end Silmaril.Formats.Compression.Lz4Hadoop
