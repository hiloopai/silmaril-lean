module

public import Silmaril.Formats.Compression.Lossless.Codecs.Defs
public import Silmaril.Formats.Compression.Lz4Raw.Defs
public import Silmaril.Formats.Compression.Snappy.Defs
public import Silmaril.Formats.Compression.Gzip.Defs
public import Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.Defs
import Silmaril.Proofs.Formats.Compression.Lossless.Codecs

/-! Lawfulness of the generic codec relations, where the existing
source-backed theory implies it, and relational soundness of the existing
readers and encoders, independent of coverage. -/

public section

namespace Silmaril.Formats.Compression.Lossless.Codecs

open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Lossless

/-- Identity is lawful. -/
theorem identity_lawful : identity.Lawful := by
  apply Proofs.Formats.Compression.Lossless.Codecs.identity_lawful

/-- Raw DEFLATE (strict, no trailing bytes) is lawful, by `DeflateSpec.Stream.functional`. -/
theorem deflate_lawful : deflate.Lawful := by
  apply Proofs.Formats.Compression.Lossless.Codecs.deflate_lawful

/-- The RFC 1952 file relation is lawful, through the sound and complete file decoder. -/
theorem gzipFile_lawful : gzipFile.Lawful := by
  apply Proofs.Formats.Compression.Lossless.Codecs.gzipFile_lawful

/-- Hadoop-framed legacy LZ4 is lawful: decompressed sizes are in the stored frames, so one budget decodes both plaintexts. -/
theorem lz4Hadoop_lawful : lz4Hadoop.Lawful := by
  apply Proofs.Formats.Compression.Lossless.Codecs.lz4Hadoop_lawful

/-- The legacy LZ4 reader is a sound decoder. -/
theorem lz4Hadoop_sound (budget : Nat) :
    (Run.ofFunction (Lz4Hadoop.decode budget)).DecodeSound lz4Hadoop := by
  apply Proofs.Formats.Compression.Lossless.Codecs.lz4Hadoop_sound

/-- The LZ4_RAW reader is a sound decoder (lawfulness open). -/
theorem lz4Raw_sound (bounds : Lz4Raw.Bounds) :
    (Run.ofFunction (Lz4Raw.decode bounds)).DecodeSound lz4Raw := by
  apply Proofs.Formats.Compression.Lossless.Codecs.lz4Raw_sound

/-- The raw Snappy reader is a sound decoder (lawfulness open). -/
theorem snappy_sound (limit : Nat) :
    (Run.ofFunction (Snappy.decode limit)).DecodeSound snappy := by
  apply Proofs.Formats.Compression.Lossless.Codecs.snappy_sound

/-- The exact-frame ZSTD reader at the RFC Huffman profile is a sound decoder (lawfulness open). -/
theorem zstdOneFrame_sound {limits : Zstd.CheckedFrame.Huffman.Limits} (tree : limits.tree = Zstd.Format.rfcTree) :
    (Run.ofFunction (Zstd.CheckedFrame.Huffman.decode limits)).DecodeSound zstdOneFrame := by
  apply Proofs.Formats.Compression.Lossless.Codecs.zstdOneFrame_sound; assumption

/-- The one-member stored-block GZIP encoder is a sound encoder. -/
theorem gzip_encoder_sound :
    (Run.ofFunction (ε := Unit) (fun plain => .ok (Gzip.encoder plain))).EncodeSound gzipFile := by
  apply Proofs.Formats.Compression.Lossless.Codecs.gzip_encoder_sound

/-- Any sound GZIP decoder recovers the plaintext from the encoder output. -/
theorem gzip_lossless {decode : Impl Unit} (sound : decode.DecodeSound gzipFile)
    {plain plain' : List UInt8} (decoded : decode (Gzip.encoder plain) (.ok plain')) : plain' = plain := by
  apply Proofs.Formats.Compression.Lossless.Codecs.gzip_lossless <;> assumption

end Silmaril.Formats.Compression.Lossless.Codecs
