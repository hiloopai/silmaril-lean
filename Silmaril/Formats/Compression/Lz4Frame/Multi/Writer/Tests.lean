module

import Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Defs

namespace Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Tests

private def require (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError s!"LZ4 stored frame: {label}")

private def exactLimits (size : Nat) : Limits :=
  ⟨frameSize size, size, blockCount size, work size⟩

private def checked (limits : Limits) (input : ByteArray) : IO (Bounds × List UInt8) := do
  match preflight limits input.size, emit limits input with
  | .ok bounds, .ok wire => return (bounds, wire)
  | _, .error cause => throw (IO.userError s!"LZ4 stored frame rejected: {repr cause}")
  | .error cause, _ => throw (IO.userError s!"LZ4 stored frame preflight mismatch: {repr cause}")

private def reject (label : String) (limits : Limits) (input : ByteArray) (expected : Error) :
    IO Unit := do
  match emit limits input with
  | .error cause => require label (cause == expected)
  | .ok _ => throw (IO.userError s!"LZ4 stored frame unexpectedly admitted: {label}")

public def run : IO Unit := do
  let input : ByteArray := ⟨Array.replicate blockSize 0xa5 ++
    Array.replicate blockSize 0x5a ++ #[0, 255, 1]⟩
  let limits := exactLimits input.size
  let (bounds, wire) ← checked limits input
  require "exact frame length and block count" (wire.length == limits.compressedLimit &&
    blockCount input.size == 3)
  require "header and exact content size" (wire.take 6 == [4, 34, 77, 24, 0x7c, 0x40] &&
    KBytes.leVal ((wire.drop 6).take 8) == input.size)
  let lastBlock := 15 + 2 * (blockSize + 8)
  require "stored size words at two full blocks and the short tail"
    ((wire.drop 15).take 4 == [0, 0, 1, 128] &&
      (wire.drop (15 + blockSize + 8)).take 4 == [0, 0, 1, 128] &&
      (wire.drop lastBlock).take 7 == [3, 0, 0, 128, 0, 255, 1])
  require "all blocks decode at the same caps"
    (match decodeCounted bounds wire with
      | .ok (3, actual) => actual == input.data.toList
      | _ => false)
  require "one-block reader still refuses additional blocks"
    (match Lz4Frame.decode bounds.toBounds wire with
      | .error .additionalBlock => true
      | _ => false)
  require "last block checksum protects the short stored payload"
    (match decodeCounted bounds (wire.modify (lastBlock + 4) (· + 1)) with
      | .error (.frame .blockChecksum) => true
      | _ => false)
  reject "one under exact frame cap" { limits with compressedLimit := wire.length - 1 } input .frameLimit
  reject "one under exact output cap" { limits with outputLimit := input.size - 1 } input .outputLimit
  reject "one under exact block cap" { limits with blockLimit := 2 } input .blockLimit
  reject "one under writer work cap" { limits with workLimit := limits.workLimit - 1 } input .workLimit
  let empty := ByteArray.empty
  let (emptyBounds, emptyWire) ← checked (exactLimits 0) empty
  require "empty emits EndMark immediately after the header"
    (emptyWire.length == 23 && (emptyWire.drop 15).take 4 == [0, 0, 0, 0] &&
      match decodeCounted emptyBounds emptyWire with
      | .ok (0, []) => true
      | _ => false)
  require "unsigned content size width checked before other caps"
    (match preflight {} (2^64) with
      | .error .contentSize => true
      | _ => false)
  IO.println "Independent LZ4 stored writer: exact extents, checksum, zero blocks and one-under budgets passed"

end Silmaril.Formats.Compression.Lz4Frame.Multi.Writer.Tests
