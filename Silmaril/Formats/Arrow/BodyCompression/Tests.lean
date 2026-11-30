module

import Silmaril.Formats.Arrow.BodyCompression.Defs
import Batteries.Data.Except
meta import Silmaril.Formats.Arrow.BodyCompression.Defs
meta import Batteries.Data.Except

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.BodyCompression

private def literal : KBytes :=
  KBytes.ofChunks 1 16 [255, 255, 255, 255, 255, 255, 255, 255, 1, 2, 3, 0xa5, 0xa5, 0xa5, 0xa5, 0xa5]

-- An empty descriptor consumes no header even at the start of a literal.
#guard Internal.planBuffer literal ⟨0, 0⟩ = .ok ⟨⟨0, 0⟩, .empty⟩
#guard Internal.planBuffer literal ⟨0, 7⟩ = .error (.truncatedPrefix 7)
#guard Internal.planBuffer literal ⟨0, 11⟩ = .ok ⟨⟨0, 11⟩, .literal⟩

#guard (Internal.expandBuffer {} literal ⟨⟨0, 11⟩, .literal⟩).map
  (fun buffer => buffer.bytes.toList) = .ok [1, 2, 3]

#guard Internal.checkExpansion 8 [⟨⟨0, 11⟩, .literal⟩, ⟨⟨16, 8⟩, .zstd 6⟩] =
  .error (.expansionLimit 9 8)
#guard Internal.checkExpansion 9 [⟨⟨0, 11⟩, .literal⟩, ⟨⟨16, 8⟩, .zstd 6⟩] = .ok ()

-- An 8 MiB window starts empty. The final raw block advances four retained
-- bytes even though it emits none.
private def historyFrame : KBytes := KBytes.ofChunks 1 21
  [4, 0, 0, 0, 0, 0, 0, 0, 0x28, 0xb5, 0x2f, 0xfd, 0, 0x68, 34, 0, 0, 42, 1, 0, 0]

#guard Internal.framePrefix historyFrame ⟨0, 21⟩ = [0x28, 0xb5, 0x2f, 0xfd, 0, 0x68]
#guard Internal.checkFrameWork { historyWork := 7 } historyFrame [⟨⟨0, 21⟩, .zstd 4⟩] =
  .error (.historyWorkLimit 8 7)
#guard Internal.checkFrameWork { historyWork := 8 } historyFrame [⟨⟨0, 21⟩, .zstd 4⟩] = .ok ()
#guard (Internal.expandBuffer {} historyFrame ⟨⟨0, 21⟩, .zstd 4⟩).map
  (fun buffer => buffer.bytes.toList) = .ok [42, 42, 42, 42]

-- The compressed block emits eight RLE literals from a three-byte payload.
private def compressedHistoryFrame : KBytes := KBytes.ofChunks 1 23
  [8, 0, 0, 0, 0, 0, 0, 0, 0x28, 0xb5, 0x2f, 0xfd, 0x20, 8, 28, 0, 0, 65, 42, 0, 1, 0, 0]

#guard Internal.checkFrameWork { historyWork := 15 } compressedHistoryFrame [⟨⟨0, 23⟩, .zstd 8⟩] =
  .error (.historyWorkLimit 16 15)
#guard (Internal.expandBuffer {} compressedHistoryFrame ⟨⟨0, 23⟩, .zstd 8⟩).map
  (fun buffer => buffer.bytes.toList) = .ok (List.replicate 8 42)

-- Both descriptors declare zero bytes. Each charges an empty raw block and
-- a terminal zero-output RLE block with its required physical payload byte.
private def emptyFrame : KBytes := KBytes.ofChunks 1 21
  [0, 0, 0, 0, 0, 0, 0, 0, 0x28, 0xb5, 0x2f, 0xfd, 0x20, 0, 0, 0, 0, 3, 0, 0, 42]

private def emptyPair : KBytes := emptyFrame ++ KBytes.leaf 3 0 ++ emptyFrame
private def emptyPlans : List BufferPlan := [⟨⟨0, 21⟩, .zstd 0⟩, ⟨⟨24, 21⟩, .zstd 0⟩]

#guard Internal.checkFrameWork { blocks := 3, historyWork := 0 } emptyPair emptyPlans =
  .error (.blockLimit 4 3)
#guard Internal.checkFrameWork { blocks := 4, historyWork := 0 } emptyPair emptyPlans = .ok ()
#guard (Internal.expandBuffer {} emptyFrame ⟨⟨0, 21⟩, .zstd 0⟩).map
  (fun buffer => buffer.bytes.toList) = .ok []

-- The longest frame header uses an explicit window, four dictionary-ID bytes
-- and eight content-size bytes. The block starts just after the preflight peek.
private def longHeaderFrame : KBytes := KBytes.ofChunks 1 29
  (List.replicate 8 0 ++ [0x28, 0xb5, 0x2f, 0xfd, 0xc3, 0] ++ List.replicate 12 0 ++ [1, 0, 0])

#guard Internal.checkFrameWork { blocks := 0 } longHeaderFrame [⟨⟨0, 29⟩, .zstd 0⟩] =
  .error (.blockLimit 1 0)
#guard (Internal.expandBuffer {} longHeaderFrame ⟨⟨0, 29⟩, .zstd 0⟩).map
  (fun buffer => buffer.bytes.toList) = .ok []

#guard Internal.checkFrameWork { entropyWork := 65545 } compressedHistoryFrame
  [⟨⟨0, 23⟩, .zstd 8⟩] = .error (.entropyWorkLimit 65546 65545)
#guard Internal.checkFrameWork { entropyWork := 65546 } compressedHistoryFrame
  [⟨⟨0, 23⟩, .zstd 8⟩] = .ok ()

#guard Internal.checkBufferBytes { bufferBytes := 12 } emptyPlans = .error (.bufferBytesLimit 0 13 12)
#guard Internal.checkBufferBytes { bufferBytes := 13, compressedBytes := 25 } emptyPlans =
  .error (.compressedBytesLimit 26 25)
#guard Internal.checkBufferBytes { bufferBytes := 13, compressedBytes := 26 } emptyPlans = .ok ()
#guard Internal.checkBufferBytes { bufferBytes := 2 } [⟨⟨0, 11⟩, .literal⟩] =
  .error (.bufferBytesLimit 0 3 2)

#guard Internal.checkSource .body (.leaf 4096 0) = .ok ()
#guard Internal.checkSource .body (.leaf 4097 0) = .error (.sourceRepresentation .body)

-- A V5 Schema with no fields and a BUFFER/ZSTD batch with no rows or
-- descriptors. The message declares eight body bytes, all padding.
private def emptySchema : KBytes := KBytes.ofChunks 1 40
  [16, 0, 0, 0, 0, 0, 10, 0, 12, 0, 10, 0, 9, 0, 4, 0,
   10, 0, 0, 0, 12, 0, 0, 0, 0, 1, 4, 0, 4, 0, 4, 0,
   4, 0, 0, 0, 0, 0, 0, 0]

private def emptyRecord : KBytes := KBytes.ofChunks 1 96
  [20, 0, 0, 0, 0, 0, 0, 0, 12, 0, 20, 0, 18, 0, 17, 0,
   12, 0, 4, 0, 12, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0,
   20, 0, 0, 0, 0, 3, 4, 0, 12, 0, 18, 0, 0, 0, 12, 0,
   8, 0, 4, 0, 12, 0, 0, 0, 20, 0, 0, 0, 24, 0, 0, 0,
   28, 0, 0, 0, 0, 0, 6, 0, 8, 0, 7, 0, 6, 0, 0, 0,
   0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def batchExtent (limits : BodyCompression.Limits) (schema record body : KBytes) :=
  (readBatch limits schema record body).map (fun batch => batch.metadata.bodyLength)

-- A compact DAG with 26 internal nodes in memory and 64 MiB of logical bytes.
private def sharedZeros : Nat → KBytes
  | 0 => .leaf 1 0
  | depth + 1 => let half := sharedZeros depth; half ++ half

private def largeSource : KBytes := sharedZeros 26
private def emptyBody : KBytes := .leaf 8 0

#guard batchExtent {} largeSource emptyRecord emptyBody = .error (.schema (.limit .metadataBytes))
#guard batchExtent {} emptySchema largeSource emptyBody = .error (.metadata (.metadata (.limit .metadataBytes)))
#guard batchExtent {} emptySchema emptyRecord (largeSource ++ emptyBody) = .error (.body (.limit .bodyBytes))
#guard batchExtent {} emptySchema emptyRecord largeSource = .error (.body (.malformed .bodyLength))

private def paddedSchema : KBytes := emptySchema ++ .leaf (emptyRecord.len - emptySchema.len) 0
private def exactCaps : BodyCompression.Limits :=
  { observation.ipc := { metadataBytes := emptyRecord.len, bodyBytes := emptyBody.len } }

#guard batchExtent exactCaps paddedSchema emptyRecord emptyBody = .ok 8
#guard batchExtent exactCaps (paddedSchema ++ .leaf 1 0) emptyRecord emptyBody =
  .error (.schema (.limit .metadataBytes))
#guard batchExtent exactCaps paddedSchema (emptyRecord ++ .leaf 1 0) emptyBody =
  .error (.metadata (.metadata (.limit .metadataBytes)))
#guard batchExtent exactCaps paddedSchema emptyRecord (.leaf 7 0) = .error (.body (.malformed .truncated))
#guard batchExtent exactCaps paddedSchema emptyRecord (.leaf 9 0) = .error (.body (.limit .bodyBytes))
#guard batchExtent { observation.ipc.bodyBytes := 7 } emptySchema emptyRecord (.leaf 7 0) =
  .error (.body (.malformed .truncated))

-- Cached caps and the declared extent win over a competing representation error.
#guard batchExtent exactCaps (.leaf 4097 0) emptyRecord emptyBody = .error (.schema (.limit .metadataBytes))
#guard batchExtent exactCaps emptySchema (.leaf 4097 0) emptyBody = .error (.metadata (.metadata (.limit .metadataBytes)))
#guard batchExtent exactCaps emptySchema emptyRecord (.leaf 4104 0) = .error (.body (.limit .bodyBytes))
#guard batchExtent {} emptySchema emptyRecord (.leaf 4104 0) = .error (.body (.malformed .bodyLength))
#guard batchExtent exactCaps paddedSchema emptyRecord (.leaf 8 (256 ^ 4096)) = .error (.sourceRepresentation .body)

-- The direct metadata readers also refuse oversized shared trees.
#guard BodyCompression.readSchema {} largeSource = .error (.limit .metadataBytes)
#guard BodyCompression.schemaNameBytes {} largeSource = .error (.limit .metadataBytes)
#guard BodyCompression.readMetadata {} [] largeSource = .error (.metadata (.limit .metadataBytes))

-- For oversized sources the compressed readers report the cap. The strict
-- reader still reports the inconsistent cache first.
private def oversizedBadCache : KBytes := .node largeSource.len largeSource emptyBody

#guard BodyCompression.readSchema {} oversizedBadCache = .error (.limit .metadataBytes)
#guard BodyCompression.schemaNameBytes {} oversizedBadCache = .error (.limit .metadataBytes)
#guard BodyCompression.readMetadata {} [] oversizedBadCache = .error (.metadata (.limit .metadataBytes))
#guard readMessage {} oversizedBadCache = .error (.malformed .source)

#guard BodyCompression.readSchema exactCaps.observation.ipc paddedSchema = .ok []
#guard BodyCompression.schemaNameBytes exactCaps.observation.ipc paddedSchema = .ok 0
#guard BodyCompression.readMetadata exactCaps.observation.ipc [] emptyRecord = .ok ⟨⟨0, [], []⟩, 8⟩
#guard BodyCompression.readSchema exactCaps.observation.ipc emptySchema = .ok []
#guard BodyCompression.schemaNameBytes exactCaps.observation.ipc emptySchema = .ok 0
#guard BodyCompression.readMetadata {} [] emptyRecord = .ok ⟨⟨0, [], []⟩, 8⟩
