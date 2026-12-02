module

import Silmaril.Formats.Compression.Lz4Frame.Multi.Defs

namespace Silmaril.Formats.Compression.Lz4Frame.Multi.Tests

private def header (flags : UInt8) (expected : Nat := 0) : List UInt8 :=
  let descriptor := [flags, 0x40] ++ (if bit flags 3 then KBytes.unpack 8 expected else [])
  magic ++ descriptor ++ [headerChecksum descriptor]

private def block (flags : UInt8) (stored : Bool) (payload : List UInt8) : List UInt8 :=
  KBytes.unpack 4 (payload.length + if stored then 2^31 else 0) ++ payload ++
    (if bit flags 4 then checksum payload else [])

private def checked (input : List UInt8) (out : Nat) (blocks : Nat) : Bounds :=
  ⟨⟨input.length, input.length, out, out⟩, blocks, input.length + out + blocks⟩

private def expect (label : String) (expected : Except Error (List UInt8))
    (actual : Except Error (List UInt8)) : IO Unit :=
  let same := match expected, actual with
    | .ok a, .ok b => decide (a = b)
    | .error a, .error b => decide (a = b)
    | _, _ => false
  unless same do
    throw (IO.userError s!"LZ4 frame {label}: expected {repr expected}, got {repr actual}")

private def reject (label : String) (expected : Error) (input : List UInt8) (out : Nat) (blocks := 2) :
    IO Unit := expect label (.error expected) (decode (checked input out blocks) input)

public def run : IO Unit := do
  let flags : UInt8 := 0x7c
  let raw := [0x13, 97, 1, 0, 0x50, 98, 99, 100, 101, 102]
  let stored := [0, 255, 1]
  let out := List.replicate 8 97 ++ [98, 99, 100, 101, 102] ++ stored
  let headerBytes := header flags out.length
  let first := block flags false raw
  let second := block flags true stored
  let body := first ++ second ++ endMark
  let wire := headerBytes ++ body ++ checksum out
  let bounds := checked wire out.length 2
  expect "exact allowances" (.ok out) (decode bounds wire)
  expect "encoded one under" (.error (.frame .frameLimit))
    (decode { bounds with compressedLimit := wire.length - 1 } wire)
  expect "decoded one under" (.error (.frame .outputLimit))
    (decode { bounds with outputLimit := out.length - 1 } wire)
  expect "block count one under" (.error .blockLimit) (decode { bounds with blockLimit := 1 } wire)
  expect "work one under" (.error .workLimit) (decode { bounds with workLimit := bounds.workLimit - 1 } wire)
  expect "work before input traversal" (.error .workLimit) (decode { bounds with workLimit := 0 } [])
  expect "exact physical extent" (.error (.frame .extent))
    (decode { bounds with compressedSize := wire.length - 1 } wire)

  match Lz4Frame.decode bounds.toBounds wire with
  | .error .additionalBlock => pure ()
  | _ => throw (IO.userError "LZ4 one-block contract changed")
  reject "header checksum" (.frame .headerChecksum)
    (wire.modify (headerBytes.length - 1) (· + 1)) out.length
  reject "second block checksum" (.frame .blockChecksum)
    (wire.modify (headerBytes.length + first.length + second.length - 1) (· + 1)) out.length
  reject "content checksum" (.frame .contentChecksum)
    (wire.modify (wire.length - 1) (· + 1)) out.length
  reject "declared content size" (.frame .contentSize)
    (header flags (out.length + 1) ++ body ++ checksum out) out.length
  reject "linked flags" (.frame .flags) (header 0x40 ++ endMark) 0
  reject "external dictionary flag" (.frame .flags) (header 0x61 ++ endMark) 0
  reject "reserved descriptor bits" (.frame .blockDescriptor)
    ((header 0x60).modify 5 (· + 1) ++ endMark) 0
  reject "skippable magic" (.frame .magic) (wire.modify 0 (fun _ => 0x50)) out.length
  reject "truncated size word" (.frame .truncated) (headerBytes ++ first ++ [3, 0, 0]) out.length
  reject "truncated payload" (.frame .truncated) (headerBytes ++ first ++ KBytes.unpack 4 (2^31 + 3) ++ [1])
    out.length
  reject "truncated trailer" (.frame .trailerExtent) (wire.take (wire.length - 1)) out.length
  reject "trailing octet" (.frame .trailerExtent) (wire ++ [0]) out.length
  reject "second frame" (.frame .trailerExtent) (wire ++ wire) out.length
  reject "encoded block maximum" (.frame .blockSize)
    (header 0x60 ++ KBytes.unpack 4 (65536 + 1) ++ endMark) 0
  let oversizeMatch := [0x1f, 97, 1, 0] ++ Lz4Raw.encodeExtension (65537 - 1 - 19 - 5) ++
    [0x50, 98, 99, 100, 101, 102]
  reject "decoded block maximum" (.frame (.raw .outputSizeMismatch))
    (header 0x60 ++ block 0x60 false oversizeMatch ++ endMark) 65537
  let noChecks := header 0x60 ++ block 0x60 true stored ++ block 0x60 true [7] ++ endMark
  expect "no optional flags" (.ok (stored ++ [7])) (decode (checked noChecks 4 2) noChecks)
  reject "cumulative stored room" (.frame .contentSize) noChecks 3
  reject "output shortage without content-size flag" (.frame .contentSize) noChecks 5
  let dependsOnPrevious := [0x03, 1, 0, 0x50, 98, 99, 100, 101, 102]
  reject "fresh raw history" (.frame (.raw .invalidOffset))
    (header 0x60 ++ block 0x60 true [97] ++ block 0x60 false dependsOnPrevious ++ endMark) 13
  let empty := header 0x60 ++ endMark
  expect "empty frame at zero blocks" (.ok []) (decode (checked empty 0 0) empty)
  let emptyStored := header 0x60 ++ block 0x60 true [] ++ endMark
  expect "zero-byte stored block counts" (.ok []) (decode (checked emptyStored 0 1) emptyStored)
  reject "no work for zero-byte stored block" .blockLimit emptyStored 0 (blocks := 0)
  IO.println "Independent LZ4 frame: ordered blocks, exact limits, checksums and localized refusals passed"

end Silmaril.Formats.Compression.Lz4Frame.Multi.Tests
