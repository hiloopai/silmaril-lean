module

public import Silmaril.Formats.Compression.Lossless.Codecs.Thms
public import Silmaril.Formats.Compression.Lossless.Codecs.Bundled.Defs
public import Silmaril.Formats.Compression.Lossless.Codecs.Scsu.Thms
public import Silmaril.Formats.Compression.Lossless.Codecs.ZstdFrame.Thms

/-! # Concrete lossless codecs

The collection of concrete byte codecs as `Lossless.Extension`s: thin adapters
to the repository's existing independent wire relations (raw DEFLATE, RFC 1952
GZIP files, Hadoop-framed legacy LZ4, LZ4_RAW, raw Snappy, and one-frame
dictionary-free Zstandard), with lawfulness and reader/encoder soundness where
proved. The lawful ones are also bundled as `Lossless Bytes`
(`Codecs.Bundled`). Kept apart from the foundational `Silmaril.Formats.Compression.Lossless`
root so that importing the generic layer pulls in no codec. -/
