module

public import Silmaril.Formats.Arrow.BodyCompression.Defs

/-! # The frame-work charge over a framed block-header chain

The ZSTD buffer preflight `Internal.scanFrameWork` charges three budgets for
one frame before any block is decoded:

* one block per block header;
* history work: `5 * retained` for a compressed block and `2 * retained`
  otherwise, before the block;
* entropy work: `65536` plus the block's execution capacity and command cap
  for a compressed block, and nothing otherwise.

`retained` is a heuristic bound, not the decoder's history. It starts at 0
and after each non-last block becomes
`min (min windowSize declared) (retained + outputBound)`, where
`outputBound` is the block maximum for a compressed block and the header size
otherwise. The capacity and command cap come from `Sequences.blockLimits`
with the frame's `declared` size as the remaining budget, not the actual
remaining output. So these charges bound preflight work by a formula of the
block headers alone. They do not measure the decoder's actual history,
table or command work, and decoding is not needed to compute them.

This module states the same charge declaratively, over the list of block
headers of a framed chain (`HeaderChain`). `chargeChain` is a function of
that list. It does not run or mention the scanner. `FrameWork.Fits` is the
admission. `FrameWork.Thms` proves that on a chain of the relation the
scanner returns exactly `chargeChain` when it fits, and fails otherwise. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.BodyCompression

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.CheckedFrame
open Internal (FrameWork)

/-- The wire extent the scanner steps over: the three header bytes and the
body, which is one byte for an RLE block. -/
def blockExtent (block : BlockHeader) : Nat := 3 + (if block.kind = 1 then 1 else block.size)

/-- A header the scanner charges in full: within the block maximum, and not
the reserved kind 3. -/
def BlockCharged (header : Header) (block : BlockHeader) : Prop :=
  block.size ≤ blockMaximum header ∧ block.kind ≠ 3

/-- The block headers of a framed chain, up to and including the first block
marked last. Each header's extent fits the remaining bytes. Any bytes after
the last block (for example a checksum) are not inspected. -/
inductive HeaderChain (header : Header) : List UInt8 → List BlockHeader → Prop where
  | last {first second third : UInt8} {rest : List UInt8} :
      (BlockHeader.ofBytes first second third).last = true →
      BlockCharged header (BlockHeader.ofBytes first second third) →
      blockExtent (BlockHeader.ofBytes first second third) ≤
        (first :: second :: third :: rest).length →
      HeaderChain header (first :: second :: third :: rest) [BlockHeader.ofBytes first second third]
  | next {first second third : UInt8} {rest : List UInt8} {blocks : List BlockHeader} :
      (BlockHeader.ofBytes first second third).last = false →
      BlockCharged header (BlockHeader.ofBytes first second third) →
      blockExtent (BlockHeader.ofBytes first second third) ≤
        (first :: second :: third :: rest).length →
      HeaderChain header ((first :: second :: third :: rest).drop
        (blockExtent (BlockHeader.ofBytes first second third))) blocks →
      HeaderChain header (first :: second :: third :: rest)
        (BlockHeader.ofBytes first second third :: blocks)

/-- The entropy charge of one block. -/
def entropyCharge (limits : Limits) (header : Header) (declared : Nat) (block : BlockHeader) :
    Nat :=
  if block.kind = 2 then
    let blockLimits := Sequences.blockLimits header limits.commandsPerBlock declared
    65536 + blockLimits.execution.capacity + blockLimits.sequences.sequences
  else 0

/-- The charge of one block on top of `work`, with retained bound `retained`. -/
def chargeBlock (limits : Limits) (header : Header) (declared retained : Nat)
    (block : BlockHeader) (work : FrameWork) : FrameWork :=
  ⟨work.blocks + 1, work.history + (if block.kind = 2 then 5 else 2) * retained,
    work.entropy + entropyCharge limits header declared block⟩

/-- The retained bound after a non-last block. -/
def nextRetained (header : Header) (declared retained : Nat) (block : BlockHeader) : Nat :=
  min (min header.windowSize declared)
    (retained + (if block.kind = 2 then blockMaximum header else block.size))

/-- The declarative frame-work charge of a header list. -/
def chargeChain (limits : Limits) (header : Header) (declared : Nat) :
    List BlockHeader → Nat → FrameWork → FrameWork
  | [], _, work => work
  | block :: blocks, retained, work =>
    let charged := chargeBlock limits header declared retained block work
    if block.last then charged
    else chargeChain limits header declared blocks (nextRetained header declared retained block)
      charged

/-- The three budgets of `Limits`. -/
def Internal.FrameWork.Fits (limits : Limits) (work : FrameWork) : Prop :=
  work.blocks ≤ limits.blocks ∧ work.history ≤ limits.historyWork ∧
    work.entropy ≤ limits.entropyWork

/-- The frame-work charge of a buffer's plans, accumulated in plan order.
An empty or `-1` passthrough plan adds nothing. A ZSTD plan adds the charge
of its frame: the payload is the magic number and the frame data, the frame
header parses from that, and the block headers after it form a chain. The
relation is stated on the payload bytes and the frame parse alone. -/
inductive PlansCharge (limits : Limits) (body : KBytes) :
    List BufferPlan → FrameWork → FrameWork → Prop where
  | nil (work : FrameWork) : PlansCharge limits body [] work work
  | other {plan : BufferPlan} {plans : List BufferPlan} {work final : FrameWork} :
      (∀ declared, plan.encoding ≠ .zstd declared) →
      PlansCharge limits body plans work final →
      PlansCharge limits body (plan :: plans) work final
  | frame {plan : BufferPlan} {plans : List BufferPlan} {declared : Nat}
      {frameData blocks : List UInt8} {header : Header} {headers : List BlockHeader}
      {work final : FrameWork} :
      plan.encoding = .zstd declared →
      (payload body plan.wire).toList = magic ++ frameData →
      parseHeader frameData = some (header, blocks) →
      HeaderChain header blocks headers →
      PlansCharge limits body plans (chargeChain limits header declared headers 0 work) final →
      PlansCharge limits body (plan :: plans) work final

end Silmaril.Formats.Arrow.BodyCompression
