module

import Silmaril.Machine.Stream.Page.Thms

namespace Silmaril.Streams

open Silmaril.Machine.Page (Page)

private def mixed : Page 2 :=
  Page.compose (Page.compose (.uniform 0xA3) (.uniform 0x9C))
    (Page.compose (.uniform 0x20) (.uniform 0xE7))

private def bits := PageContent.toFixedBits (PageContent.ofPage mixed)

example : bits.toByteAligned.toBytes = [0xA3, 0x9C, 0x20, 0xE7] ∧
    (FixedBits.packedWordEquiv 32 bits).val = 0xA39C20E7 ∧
    bits.toPackedLE.val = 0xE7209CA3 := by decide +kernel

-- The slice takes one nibble from each of two different bytes.
example : (bits.slice 4 8 (by decide)).toBitVec = 0x39#8 := by decide +kernel

example : bits.val.bits.get 31 = true ∧ bits.val.bits.get 32 = false ∧
    (PageContent.ofPage mixed).toByteStream.get 4 = 0 := by decide +kernel

example : (FixedBits.ofBitVec (0#0)).val.toList = [] ∧
    (FixedBits.ofBitVec (0#0)).val.bits.get 0 = false := by decide +kernel

private def uncompressed : Page 1 := .branch (.uniform 0xA3) (.uniform 0xA3)

example : (Page.ofPacked 1 uncompressed.toPacked).nodeCount = 1 ∧
    uncompressed.nodeCount = 3 := by decide +kernel

example : Page.ofPacked 1 uncompressed.toPacked ≠ uncompressed := by
  intro h
  have hn := congrArg Page.nodeCount h
  change 1 = 3 at hn
  contradiction

example : PageContent.ofPage (Page.ofPacked 1 uncompressed.toPacked) =
    PageContent.ofPage uncompressed :=
  (PageContent.ofPage_eq_iff _ _).2 (fun _ hi => Page.read_ofPacked_toPacked _ hi)

end Silmaril.Streams
