module

public import Silmaril.Formats.Compression.Lossless.Bundled.Defs
public import Silmaril.Formats.Compression.Lossless.Codecs.Thms

/-! Concrete byte codes bundled as `Lossless Bytes`, for exactly the adapters
whose lawfulness is proved. LZ4_RAW, raw Snappy and one-frame Zstandard are not
bundled: their lawfulness is open, and they stay available as unbundled
`Extension`s with sound readers. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Codecs.Bundled

/-- Identity. -/
def identity : Lossless Bytes := ⟨Codecs.identity, Codecs.identity_lawful⟩

/-- Raw DEFLATE (strict, no trailing bytes). -/
def deflate : Lossless Bytes := ⟨Codecs.deflate, Codecs.deflate_lawful⟩

/-- RFC 1952 GZIP files. -/
def gzipFile : Lossless Bytes := ⟨Codecs.gzipFile, Codecs.gzipFile_lawful⟩

/-- Hadoop-framed legacy LZ4. -/
def lz4Hadoop : Lossless Bytes := ⟨Codecs.lz4Hadoop, Codecs.lz4Hadoop_lawful⟩

end Silmaril.Formats.Compression.Lossless.Codecs.Bundled
