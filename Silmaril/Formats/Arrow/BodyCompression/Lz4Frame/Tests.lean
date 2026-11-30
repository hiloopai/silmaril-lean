module

import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Defs
import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Parser

public section

namespace Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Tests

open Lean (Json)
open Silmaril.Formats.Arrow (Buffer)

private def check (label : String) (passed : Bool) : IO Unit :=
  unless passed do throw (IO.userError label)

private def pack (bytes : ByteArray) : KBytes :=
  let chunks := (List.range ((bytes.size + 255) / 256)).map fun index =>
    KBytes.leVal (bytes.extract (256 * index) (256 * (index + 1))).data.toList
  KBytes.ofChunks 256 bytes.size chunks

private def readSpan (json : Json) : Except String (Nat × Nat × List Buffer) := do
  let start ← json.getObjValAs? Nat "start"
  let length ← json.getObjValAs? Nat "length"
  let descriptors ← (← json.getObjValAs? (List Json) "wires").mapM fun entry => do
    return ⟨← entry.getObjValAs? Nat "offset", ← entry.getObjValAs? Nat "length"⟩
  return (start, length, descriptors)

private def expectError (label : String) (result : Except Error (List Expanded))
    (expected : Error) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"{label}: unexpectedly accepted")
  | .error error => check s!"{label}: expected {repr expected}, got {repr error}" (error == expected)

private def fixture : IO Unit := do
  let folder : System.FilePath := "tests/formats/arrow-ipc/lz4-frame"
  let wire ← IO.FS.readBinFile (folder / "mixed-values-lz4.arrows")
  let plain ← IO.FS.readBinFile (folder / "mixed-values-plain.arrows")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile (folder / "manifest.json")))
  let pairs ← IO.ofExcept (json.getObjValAs? (List Json) "bodies")
  check "two dictionary and two record bodies" (pairs.length == 4)
  for (pair, ordinal) in pairs.zipIdx do
    let (start, length, wires) ← IO.ofExcept (readSpan (← IO.ofExcept (pair.getObjVal? "wire")))
    let (plainStart, _, logical) ← IO.ofExcept (readSpan (← IO.ofExcept (pair.getObjVal? "logical")))
    let original := wire.extract start (start + length)
    let body := pack original
    let decoded ← match readBody {} length body wires with
      | .ok decoded => pure decoded
      | .error error => throw (IO.userError s!"body {ordinal}: {repr error}")
    check s!"body {ordinal}: physical descriptor order" (decoded.map (·.plan.wire) == wires)
    check s!"body {ordinal}: descriptor count" (decoded.length == logical.length)
    for ((buffer, reference), index) in (decoded.zip logical).zipIdx do
      let first := plainStart + reference.offset
      let expected := plain.extract first (first + reference.length)
      check s!"body {ordinal} buffer {index} logical bytes"
        (buffer.bytes.len == reference.length && buffer.bytes.eqByteArray expected)
    if ordinal == 0 then
      expectError "overlap at second dictionary buffer"
        (readBody {} length body (wires.set 1 ⟨0, 149⟩)) (.descriptor 1 .extent)
      expectError "out-of-body dictionary buffer"
        (readBody {} length body (wires.set 2 ⟨184, 57⟩)) (.descriptor 2 .extent)
      expectError "short prefix"
        (readBody {} length body (wires.set 1 ⟨32, 7⟩)) (.descriptor 1 (.prefix (.truncatedPrefix 7)))
      expectError "negative length other than sentinel"
        (readBody {} length (pack (original.set! 39 128)) wires)
        (.descriptor 1 (.prefix (.invalidLengthWord (2^63 + 132))))
      expectError "false declared output size in second dictionary buffer"
        (readBody {} length (pack (original.set! 32 133)) wires)
        (.descriptor 1 (.frame (.raw .outputSizeMismatch)))
      expectError "aggregate expansion before decoding"
        (readBody { expandedBytes := 2087 } length (pack (original.set! 8 0)) wires)
        (.expansionLimit 2088 2087)
      expectError "aggregate compressed bytes"
        (readBody { compressedBytes := 200 } length body wires) (.compressedBytesLimit 201 200)
      expectError "descriptor count" (readBody { buffers := 2 } length body wires) (.descriptorLimit 2)
      expectError "per-buffer materialization"
        (readBody { bufferBytes := 272 } length body wires) (.bufferBytesLimit 1 273 272)
      expectError "exact body extent" (readBody {} (length - 8) body wires)
        (.body (.malformed .bodyLength))

private def sameFrameResult
    (actual expected : Except Compression.Lz4Frame.Error (List UInt8)) : Bool :=
  match actual, expected with
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

private def synthetic : IO Unit := do
  -- A literal sentinel and empty descriptor in the same body. PyArrow's
  -- Python IPC options do not expose the C++ minimum savings setting.
  let literal : ByteArray := ⟨#[255, 255, 255, 255, 255, 255, 255, 255, 97, 98, 99, 0, 0, 0, 0, 0]⟩
  let .ok [value, empty] := readBody {} 16 (pack literal) [⟨0, 11⟩, ⟨16, 0⟩]
    | throw (IO.userError "literal sentinel with an empty descriptor")
  check "literal excludes prefix and padding" (value.bytes.toList == [97, 98, 99])
  check "empty descriptor claims no bytes" (empty.bytes.len == 0)

  -- A stored block with independent XXH32 checks from libxxhash.
  let stored : List UInt8 :=
    [0x04, 0x22, 0x4d, 0x18, 0x7c, 0x40, 3, 0, 0, 0, 0, 0, 0, 0, 0x74,
     3, 0, 0, 0x80, 97, 98, 99, 0xff, 0x53, 0xd1, 0x32, 0, 0, 0, 0, 0xff, 0x53, 0xd1, 0x32]
  let bounds : Compression.Lz4Frame.Bounds := ⟨stored.length, 64, 3, 4⟩
  let decode := Compression.Lz4Frame.decode bounds
  check "stored block with size and both checksums" (sameFrameResult (decode stored) (.ok [97, 98, 99]))
  check "header checksum" (sameFrameResult (decode (stored.set 14 0)) (.error .headerChecksum))
  check "block checksum" (sameFrameResult (decode (stored.set 22 0)) (.error .blockChecksum))
  check "content checksum" (sameFrameResult (decode (stored.set 30 0)) (.error .contentChecksum))
  check "extra block refused" (sameFrameResult (decode (stored.set 26 1)) (.error .additionalBlock))
  check "overlong frame refused" (sameFrameResult (decode (stored ++ [0])) (.error .extent))
  check "content-size flag agrees with caller"
    (sameFrameResult (Compression.Lz4Frame.decode { bounds with expectedSize := 2 } stored) (.error .contentSize))
  let emptyFrame : List UInt8 := [0x04, 0x22, 0x4d, 0x18, 0x60, 0x40, 0x82, 0, 0, 0, 0]
  check "empty LZ4 frame" (sameFrameResult (Compression.Lz4Frame.decode ⟨11, 11, 0, 0⟩ emptyFrame) (.ok []))

def run : IO Unit := do
  fixture
  synthetic
  IO.println "Arrow IPC BUFFER/LZ4_FRAME: original dictionary and record buffers and scoped refusals passed"

end Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Tests
