module

public import Silmaril.Formats.Compression.Lossless.Lawful.Defs
public import Silmaril.Formats.Compression.ContainerSpec.Defs
public import Silmaril.Formats.Compression.Snappy.Wire.Defs
public import Silmaril.Formats.Compression.Zstd.Format.Defs
public import Silmaril.Formats.Compression.Lz4Hadoop.Defs

/-! The repository's decoder-independent codec relations as `Extension`s.

These are thin adapters to existing independent wire relations, not forks:
each extension unfolds to the cited relation. They are generic compression
formats, not tied to any container that uses them. `Thms.lean` proves which ones are lawful (right-unique) from the existing
source-backed theory, and separately proves relational decoder soundness for
the existing readers.

| Extension | Relation | Lawful |
| --- | --- | --- |
| `identity` | `plain = stored` | yes |
| `deflate` | `DeflateSpec.Stream .strict stored plain []` | yes (`Stream.functional`) |
| `gzipFile` | `ContainerSpec.GzipFile` (RFC 1952 file) | yes (`gzipDecompress_iff`) |
| `lz4Hadoop` | `Lz4Hadoop.Frames` | yes (sizes in the stored frames) |
| `lz4Raw` | `Lz4Raw.Wire` with `Lz4Raw.Denotes` | open: no functional lemma yet |
| `snappy` | `Snappy.Wire.Decodes` | open: reader completeness not proved |
| `zstdOneFrame` | `Zstd.Format.Decodes` | open: no functional lemma yet | -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless.Codecs

def identity : Extension := fun stored plain => plain = stored

def deflate : Extension := fun stored plain => DeflateSpec.Stream .strict stored plain []

def gzipFile : Extension := fun stored plain => ContainerSpec.GzipFile stored plain

def lz4Raw : Extension := fun stored plain =>
  ∃ block, Lz4Raw.Wire stored block ∧ Lz4Raw.Denotes none [] block plain

def lz4Hadoop : Extension := fun stored plain => Lz4Hadoop.Frames stored plain

def snappy : Extension := fun stored plain => Snappy.Wire.Decodes stored plain

/-- Zstandard, scoped: exactly one frame, with no dictionary (dictionary id 0),
admitted under some finite budget (`Zstd.Format.Decodes`). Skippable frames,
concatenated frames, and dictionaries are not admitted, so this is a sub-relation
of RFC 8878 Zstandard data. -/
def zstdOneFrame : Extension := fun stored plain => Zstd.Format.Decodes stored plain

end Silmaril.Formats.Compression.Lossless.Codecs
