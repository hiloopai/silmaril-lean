module

public import Silmaril.Formats.Arrow.BodyCompression.FrameWork.Defs
import Silmaril.Proofs.Formats.Arrow.BodyCompression.FrameWork

/-! # The scanner computes the declarative frame-work charge

On one frame:

* every frame of `Huffman.FrameWire` has a framed block-header chain after
  its header (`frameWire_headerChain`), covering raw, RLE and compressed
  blocks up to the last block;
* on such a chain, `Internal.scanFrameWork` succeeds exactly when
  `chargeChain` fits the limits, and then returns it (`scan_iff`).

The lift to `Internal.measureFrameWork` over a buffer's plans is separate. It
must also relate the scanner's start (the frame header parsed from the
bounded prefix) to the frame's header and block offset. -/

public section

namespace Silmaril.Formats.Arrow.BodyCompression

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.CheckedFrame
open Internal (FrameWork)

theorem scan_ok {limits : Limits} {body : KBytes} {header : Header} {declared : Nat}
    (source : body.wf = true) {bytes : List UInt8} {blocks : List BlockHeader}
    (chain : HeaderChain header bytes blocks) {offset retained : Nat} {work : FrameWork}
    (window : (body.toList.drop offset).take bytes.length = bytes)
    (fits : (chargeChain limits header declared blocks retained work).Fits limits) :
    Internal.scanFrameWork limits body header declared offset bytes.length retained work =
      .ok (chargeChain limits header declared blocks retained work) :=
  Proofs.Formats.Arrow.BodyCompression.FrameWork.scan_ok source chain window fits

theorem scan_iff {limits : Limits} {body : KBytes} {header : Header} {declared : Nat}
    (source : body.wf = true) {bytes : List UInt8} {blocks : List BlockHeader}
    (chain : HeaderChain header bytes blocks) {offset retained : Nat} {work result : FrameWork}
    (window : (body.toList.drop offset).take bytes.length = bytes) :
    Internal.scanFrameWork limits body header declared offset bytes.length retained work =
        .ok result ↔
      (chargeChain limits header declared blocks retained work).Fits limits ∧
        result = chargeChain limits header declared blocks retained work :=
  Proofs.Formats.Arrow.BodyCompression.FrameWork.scan_iff source chain window

theorem headerChain_of_blocksWire {profile : Huffman.TreeDescription.Limits} {header : Header}
    {commands remaining : Nat} {prior : CompressedBlock.Huffman.State profile}
    {input : List UInt8} {chunks : List (List UInt8)} {trailer : List UInt8}
    {final : CompressedBlock.Huffman.State profile}
    (wire : Huffman.BlocksWire header commands remaining prior input chunks trailer final) :
    ∃ blocks, HeaderChain header input blocks :=
  Proofs.Formats.Arrow.BodyCompression.FrameWork.headerChain_of_blocksWire wire

theorem frameWire_headerChain {limits : Huffman.Limits} {input output : List UInt8}
    {header : Header} (wire : Huffman.FrameWire limits input output header) :
    ∃ frameData blocks headers, input = magic ++ frameData ∧
      parseHeader frameData = some (header, blocks) ∧ HeaderChain header blocks headers :=
  Proofs.Formats.Arrow.BodyCompression.FrameWork.frameWire_headerChain wire

end Silmaril.Formats.Arrow.BodyCompression
