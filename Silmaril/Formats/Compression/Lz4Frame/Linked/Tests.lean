module

import Silmaril.Formats.Compression.Lz4Frame.Linked.Thms

namespace Silmaril.Formats.Compression.Lz4Frame.Linked.Tests

open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Lz4Frame

private def header (flags : UInt8) (expected : Nat) : List UInt8 :=
  let descriptor := [flags, 0x40] ++ (if bit flags 3 then KBytes.unpack 8 expected else [])
  magic ++ descriptor ++ [headerChecksum descriptor]

private def block (flags : UInt8) (stored : Bool) (payload : List UInt8) : List UInt8 :=
  KBytes.unpack 4 (payload.length + if stored then 2^31 else 0) ++ payload ++
    (if bit flags 4 then checksum payload else [])

private def bounds (wire out : List UInt8) : Bounds :=
  ⟨⟨wire.length, wire.length, out.length, out.length⟩, 8, wire.length + out.length + 8⟩

private def require (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

private def isError (wanted : Error) : Except Error (List UInt8) → Bool
  | .error got => decide (got = wanted)
  | .ok _ => false

public def run : IO Unit := do
  let flags : UInt8 := 0x5c
  let first := block flags true [97]
  let second := block flags false [0x00, 1, 0, 0x50, 98, 99, 100, 101, 102]
  let out := [97, 97, 97, 97, 97, 98, 99, 100, 101, 102]
  let wire := header flags out.length ++ first ++ second ++ endMark ++ checksum out
  let result := decode (bounds wire out) wire
  require "linked cross-block output" (match result with | .ok bytes => bytes = out | _ => false)
  require "linked quota refusal" (isError .blockLimit (decode { bounds wire out with blockLimit := 1 } wire))
  require "linked work quota refusal" (isError .workLimit
    (decode { bounds wire out with workLimit := wire.length + out.length + 1 } wire))
  require "encoded limit refusal" (isError (.frame .frameLimit)
    (decode { bounds wire out with compressedLimit := wire.length - 1 } wire))
  require "expanded limit refusal" (isError (.frame .outputLimit)
    (decode { bounds wire out with outputLimit := out.length - 1 } wire))
  require "trailing bytes refusal" (isError (.frame .extent)
    (decode (bounds wire out) (wire ++ [0])))
  require "linked checksum refusal" (isError (.frame .contentChecksum)
    (decode (bounds (wire.modify (wire.length - 1) (· + 1)) out)
      (wire.modify (wire.length - 1) (· + 1))))
  require "independent flags refused" (isError (.frame .flags)
    (decode (bounds (header 0x7c 0 ++ endMark) []) (header 0x7c 0 ++ endMark)))
  let empty := header 0x4c 0 ++ endMark ++ checksum []
  require "empty linked frame" (match decode (bounds empty []) empty with | .ok bytes => bytes = [] | _ => false)
  IO.println "Linked LZ4 frame: history, checksums, extents and quota refusals passed"

end Silmaril.Formats.Compression.Lz4Frame.Linked.Tests
