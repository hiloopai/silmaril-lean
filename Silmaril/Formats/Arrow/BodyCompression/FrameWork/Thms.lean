module

public import Silmaril.Formats.Arrow.BodyCompression.FrameWork.Defs
import Silmaril.Proofs.Formats.Arrow.BodyCompression.FrameWork
import Silmaril.Proofs.Formats.Arrow.BodyCompression.MeasureFrameWork
import Silmaril.Proofs.Formats.Arrow.BodyCompression.FrameWorkUnique

/-! # The scanner computes the declarative frame-work charge

On one frame:

* every frame of `Huffman.FrameWire` has a framed block-header chain after
  its header (`frameWire_headerChain`), covering raw, RLE and compressed
  blocks up to the last block;
* on such a chain, `Internal.scanFrameWork` succeeds exactly when
  `chargeChain` fits the limits, and then returns it (`scan_iff`).

Over a buffer's plans, `Internal.measureFrameWork` accumulates the charge of
each ZSTD plan's frame in plan order, starting from the frame header parsed
from the bounded prefix. For buffers of `BuffersWire`, that prefix parse
recovers the frame's own header and the exact block offset. So the plans have
a declarative charge (`plansCharge_exists`), and `measureFrameWork` succeeds
exactly when it fits, returning it (`measureFrameWork_iff`). -/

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

theorem plansCharge_exists {limits : Limits} {body : KBytes} {wires : List Buffer}
    {buffers : List ExpandedBuffer} (wire : BuffersWire limits body wires buffers) :
    ∃ work, PlansCharge limits body (buffers.map (·.plan)) {} work :=
  Proofs.Formats.Arrow.BodyCompression.MeasureFrameWork.plansCharge_exists wire

theorem measureFrameWork_iff {limits : Limits} {body : KBytes} {wires : List Buffer}
    {buffers : List ExpandedBuffer} (wire : BuffersWire limits body wires buffers)
    {work result : FrameWork} (charge : PlansCharge limits body (buffers.map (·.plan)) {} work) :
    Internal.measureFrameWork limits body (buffers.map (·.plan)) = .ok result ↔
      work.Fits limits ∧ result = work :=
  Proofs.Formats.Arrow.BodyCompression.MeasureFrameWork.measureFrameWork_iff wire charge

/-- The computed frame-work admission of a buffer list of the relation is
the declarative one. -/
theorem frameWork_iff {limits : Limits} {body : KBytes} {wires : List Buffer}
    {buffers : List ExpandedBuffer} (wire : BuffersWire limits body wires buffers) :
    (∃ work, Internal.measureFrameWork limits body (buffers.map (·.plan)) = .ok work) ↔
      ∀ work, PlansCharge limits body (buffers.map (·.plan)) {} work → work.Fits limits :=
  Proofs.Formats.Arrow.BodyCompression.MeasureFrameWork.frameWork_iff wire

/-- The bytes determine their framed block-header chain. -/
theorem HeaderChain.unique {header : Header} {bytes : List UInt8}
    {blocks blocks' : List BlockHeader} (chain : HeaderChain header bytes blocks)
    (chain' : HeaderChain header bytes blocks') : blocks = blocks' :=
  Proofs.Formats.Arrow.BodyCompression.FrameWorkUnique.headerChain_unique chain chain'

/-- The plans and the starting work determine the plan charge. -/
theorem PlansCharge.unique {limits : Limits} {body : KBytes} {plans : List BufferPlan}
    {work final final' : FrameWork} (charge : PlansCharge limits body plans work final)
    (charge' : PlansCharge limits body plans work final') : final = final' :=
  Proofs.Formats.Arrow.BodyCompression.FrameWorkUnique.plansCharge_unique charge charge'

end Silmaril.Formats.Arrow.BodyCompression
