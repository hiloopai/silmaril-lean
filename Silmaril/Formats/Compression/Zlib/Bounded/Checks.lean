module

import Silmaril.Formats.Compression.Zlib.Bounded.Thms
import Silmaril.Formats.Compression.Vectors
meta import Silmaril.Formats.Compression.Zlib.Bounded.Defs
meta import Silmaril.Formats.Compression.Vectors
meta import Silmaril.Formats.Compression.Corpus.Defs

/-! Whole-member regressions. The literal fixtures pin CPython/zlib 1.3.1
outputs. These executable checks supplement the theorems in `Thms`. -/

namespace Silmaril.Formats.Compression.Zlib.Bounded

private def refused (member : ByteArray) (budget : Nat) (why : InflateError) : Bool :=
  match decompressBounded budget member with
  | .error e => e == why
  | .ok _ => false

private def boundary (member expected : ByteArray) : Bool :=
  zlibDecompress member == some expected &&
  (decompressBounded expected.size member).toOption == some expected &&
  (decompressBounded (expected.size + 1) member).toOption == some expected &&
  (expected.size == 0 || refused member (expected.size - 1) .outputLimit)

#guard boundary ⟨#[0x78, 0x9c, 3, 0, 0, 0, 0, 1]⟩ ByteArray.empty
#guard boundary zlibCpythonStored helloBytes
#guard boundary zlibCpythonFixed helloBytes
#guard refused zlibCpythonFixed 0 .outputLimit

-- A large budget is a ceiling, never an initial capacity or a machine-word cast.
#guard (decompressBounded (2^64) zlibCpythonFixed).toOption == some helloBytes

-- Dynamic/fixed/dynamic blocks, overlapping length-258 copies, flushes and small windows.
#guard boundary ⟨Corpus.zlibLevel6.toArray⟩ ⟨Corpus.zlibLevel6Data.toArray⟩
#guard boundary ⟨Corpus.zlibLevel9Blocks.toArray⟩ ⟨Corpus.zlibLevel9BlocksData.toArray⟩
#guard boundary ⟨Corpus.zlibHuffmanOnly.toArray⟩ ⟨Corpus.zlibHuffmanOnlyData.toArray⟩
#guard boundary ⟨Corpus.zlibRle.toArray⟩ ⟨Corpus.zlibRleData.toArray⟩
#guard boundary ⟨Corpus.zlibFixed.toArray⟩ ⟨Corpus.zlibFixedData.toArray⟩
#guard boundary ⟨Corpus.zlibFlushes.toArray⟩ ⟨Corpus.zlibFlushesData.toArray⟩
#guard boundary ⟨Corpus.zlibWindow9.toArray⟩ ⟨Corpus.zlibWindow9Data.toArray⟩
#guard refused ⟨Corpus.zlibRle.toArray⟩ 16 .outputLimit

/-- `c = zlib.compressobj(level=0)`, then `c.compress(b"hi") + c.flush(zlib.Z_SYNC_FLUSH)
+ c.compress(b"!") + c.flush()`. Each stored block fits in two bytes on its own. -/
private def storedBlocks : ByteArray :=
  ⟨#[0x78, 0x01, 0, 2, 0, 0xfd, 0xff, 0x68, 0x69, 0, 0, 0, 0xff, 0xff,
     1, 1, 0, 0xfe, 0xff, 0x21, 0x02, 0x2e, 0, 0xf3]⟩

#guard boundary storedBlocks "hi!".toUTF8

-- No payload exists. The valid LEN/NLEN pair alone triggers refusal at 4.
private def missing : ByteArray := zlibCpythonStored.extract 0 7
#guard refused missing 4 .outputLimit
#guard refused missing 5 .invalid
#guard refused ⟨#[0x78, 1, 1, 5, 0, 0, 0]⟩ 0 .invalid -- bad NLEN
#guard refused ⟨#[0x78, 0x9c, 7]⟩ 0 .invalid -- reserved block type
#guard refused ⟨Corpus.zlibDict.toArray⟩ 0 .invalid
#guard refused ⟨Corpus.badHeader.toArray⟩ 0 .invalid
#guard refused ⟨Corpus.badBody.toArray⟩ 1024 .invalid
#guard refused (zlibCpythonFixed ++ zlibCpythonFixed) 5 .invalid
#guard refused (zlibCpythonFixed.extract 0 12) 5 .invalid
#guard refused (zlibCpythonFixed.extract 0 12 ++ ⟨#[0]⟩) 5 .invalid
#guard refused (zlibCpythonFixed.extract 0 12 ++ ⟨#[0]⟩) 4 .outputLimit

end Silmaril.Formats.Compression.Zlib.Bounded
