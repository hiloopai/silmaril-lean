module

import Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress.Defs

namespace Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress.Tests

private def require (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError s!"LZ4 independent run frame: {label}")

private def accepted (result : Except Error (List UInt8)) : IO (List UInt8) :=
  match result with
  | .ok bytes => pure bytes
  | .error cause => throw (IO.userError s!"LZ4 independent run frame refused: {repr cause}")

private def rejects (result : Except Error (List UInt8)) (cause : Error) : Bool :=
  match result with
  | .error reason => reason == cause
  | .ok _ => false

public def run : IO Unit := do
  let stored := Array.replicate (blockSize - 1) 0xcc |>.push 1
  let input : ByteArray :=
    ⟨Array.replicate blockSize 97 ++ stored ++ Array.replicate blockSize 122⟩
  let encoded := 23 + 3 * 8 + blockSize + 2 * 267
  let exact : Limits := ⟨encoded, input.size, 3, work input.size encoded⟩
  let wire ← accepted (emit exact input)
  require "exact cumulative caps and strictly smaller carrier"
    (wire.length == encoded && encoded < Writer.frameSize input.size)
  let second := 15 + 267 + 8
  let third := second + blockSize + 8
  require "compressed, stored, compressed words and actual distance-one tokens"
    ((wire.drop 15).take 8 == [11, 1, 0, 0, 0x1f, 97, 1, 0] &&
      (wire.drop second).take 4 == [0, 0, 1, 128] &&
      (wire.drop third).take 8 == [11, 1, 0, 0, 0x1f, 122, 1, 0])
  require "same-cap reader consumes every block in order"
    (match Multi.decodeCounted (readerBounds exact input.size encoded) wire with
    | .ok (3, decoded) => decoded == input.data.toList
    | _ => false)
  require "encoded cap one under" (rejects
    (emit { exact with compressedLimit := encoded - 1 } input) .frameLimit)
  require "output cap one under" (rejects
    (emit { exact with outputLimit := input.size - 1 } input) .outputLimit)
  require "block cap one under" (rejects (emit { exact with blockLimit := 2 } input) .blockLimit)
  require "aggregate work cap one under" (rejects
    (emit { exact with workLimit := exact.workLimit - 1 } input) .workLimit)
  require "source planning cap one under"
    (match preflightSource { exact with workLimit := planningWork input.size - 1 } input.size with
    | .error .workLimit => true
    | _ => false)
  let empty := ByteArray.empty
  require "empty parity" ((← accepted (emit ⟨23, 0, 0, work 0 23⟩ empty)) ==
    (← accepted (Writer.emit {} empty)))
  let short : ByteArray := ⟨Array.replicate 12 97⟩
  require "minimum raw tail rule falls back to stored"
    ((← accepted (emit defaultLimits short)) == (← accepted (Writer.emit {} short)))
  IO.println "Independent LZ4 run writer: two real matches, stored fallback, and cumulative limits passed"

end Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Compress.Tests
