module

public import Silmaril.Formats.Feather.V2.Zstd.Fixture
public import Silmaril.Proofs.Formats.Feather.V2.ZstdObservation
public import Silmaril.Formats.Arrow.BodyCompression.FrameWork.Defs
public import Silmaril.Formats.Arrow.BodyCompression.Thms
public import Silmaril.Formats.Feather.V2.Zstd.Complete.Defs
import Silmaril.Formats.Feather.V2.Zstd.Complete.Thms
import Silmaril.Formats.Arrow.BodyCompression.FrameWork.Thms
import Silmaril.Formats.Arrow.BodyCompression.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
-- Kernel evaluation of the component parses below needs these bodies.
import all Silmaril.Formats.Arrow.Metadata.Defs
import all Init.Data.Array.Basic

@[expose] public section

/-! Readback of the pinned Zstd fixture from `Zstd.readFile_complete_of_charge`.

The whole-file reader `readFile` and the frame-work scanner are not run. The
relation witness is `ZstdObservation.rel`. Every admission premise is
established separately:

* the schema rope guard, by kernel evaluation of `compactSource` on the
  Schema bytes, and the name bound, as arithmetic on the expected fields;
* for the record witness of the single footer block: the rope guards by
  kernel evaluation of `compactSource`, the byte budgets as arithmetic on the
  plans, and the frame-work fit by one explicit `PlansCharge` derivation and
  `PlansCharge.unique`.

The footer, schema size, record metadata size, metadata and plans of any
witness are pinned by component parses (`readIndex`, `readEnvelope`,
`readMetadata`, `planBuffers`), evaluated by the kernel, and the
corresponding equations in the witness. -/

namespace Silmaril.Proofs.Formats.Feather.V2.ZstdReadback

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Arrow.BodyCompression
open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.CheckedFrame
open Silmaril.Formats.Feather.V2 Silmaril.Formats.Feather.V2.Zstd
open Silmaril.Formats.Feather.V2.Zstd.Fixture
open Silmaril.Proofs.Formats.Feather.V2.ZstdObservation (body wires metadata)

/-! ## The planned descriptors and their frames -/

def plans : List BufferPlan :=
  [⟨⟨0, 18⟩, .zstd 1⟩, ⟨⟨24, 33⟩, .zstd 16⟩, ⟨⟨64, 18⟩, .zstd 1⟩, ⟨⟨88, 32⟩, .zstd 20⟩,
    ⟨⟨120, 22⟩, .zstd 5⟩]

private theorem plannedCheck : (match Internal.planBuffers body 0 wires with
    | .ok found => decide (found = plans) | .error _ => false) = true := by
  decide +kernel

theorem planned : Internal.planBuffers body 0 wires = .ok plans := by
  have check := plannedCheck
  split at check
  · rename_i found h
    simp only [decide_eq_true_eq] at check
    rw [h, check]
  · exact absurd check Bool.false_ne_true

def frameHeader (size : Nat) : Header := ⟨size, true, false, 0, some size⟩

theorem frames :
    (payload body ⟨0, 18⟩).toList = Silmaril.Formats.Compression.Zstd.magic ++ [32, 1, 9, 0, 0,
        13] ∧
    (payload body ⟨24, 33⟩).toList =
      Silmaril.Formats.Compression.Zstd.magic ++ [32, 16, 129, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 249,
          255, 255, 255, 255, 255, 255, 127] ∧
    (payload body ⟨64, 18⟩).toList = Silmaril.Formats.Compression.Zstd.magic ++ [32, 1, 9, 0, 0,
        11] ∧
    (payload body ⟨88, 32⟩).toList =
      Silmaril.Formats.Compression.Zstd.magic ++ [32, 20, 125, 0, 0, 72, 0, 0, 0, 0, 3, 5, 0, 0, 0,
          1, 0, 27, 78, 11] ∧
    (payload body ⟨120, 22⟩).toList = Silmaril.Formats.Compression.Zstd.magic ++ [32, 5, 41, 0, 0,
        111, 110, 101, 195, 169] := by
  decide +kernel

def work : Internal.FrameWork :=
  chargeChain {} (frameHeader 5) 5 [BlockHeader.ofBytes 41 0 0] 0 <|
  chargeChain {} (frameHeader 20) 20 [BlockHeader.ofBytes 125 0 0] 0 <|
  chargeChain {} (frameHeader 1) 1 [BlockHeader.ofBytes 9 0 0] 0 <|
  chargeChain {} (frameHeader 16) 16 [BlockHeader.ofBytes 129 0 0] 0 <|
  chargeChain {} (frameHeader 1) 1 [BlockHeader.ofBytes 9 0 0] 0 {}

theorem work_fits : work.Fits ({} : Zstd.Limits) := by
  unfold Internal.FrameWork.Fits
  decide +kernel

private theorem frameCharge {plan : BufferPlan} {plans : List BufferPlan} {size : Nat}
    {frameData rest : List UInt8} {first : UInt8} {work final : Internal.FrameWork}
    (encoding : plan.encoding = .zstd size)
    (payloadEq : (payload body plan.wire).toList =
      Silmaril.Formats.Compression.Zstd.magic ++ frameData)
    (parsed : parseHeader frameData = some (frameHeader size, first :: 0 :: 0 :: rest))
    (isLast : (BlockHeader.ofBytes first 0 0).last = true)
    (charged : BlockCharged (frameHeader size) (BlockHeader.ofBytes first 0 0))
    (fits : blockExtent (BlockHeader.ofBytes first 0 0) ≤ (first :: 0 :: 0 :: rest).length)
    (next : PlansCharge {} body plans
      (chargeChain {} (frameHeader size) size [BlockHeader.ofBytes first 0 0] 0 work) final) :
    PlansCharge {} body (plan :: plans) work final :=
  .frame encoding payloadEq parsed (.last isLast charged fits) next

theorem charge : PlansCharge {} body plans {} work := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := frames
  refine frameCharge (size := 1) (frameData := [32, 1, 9, 0, 0, 13])
    (first := 9) (rest := [13]) rfl f1 (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) ?_
  refine frameCharge (size := 16) (frameData := [32, 16, 129, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 249,
      255, 255, 255, 255, 255, 255, 127])
    (first := 129) (rest := [1, 0, 0, 0, 0, 0, 0, 0, 249, 255, 255, 255, 255, 255, 255,
        127]) rfl f2 (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) ?_
  refine frameCharge (size := 1) (frameData := [32, 1, 9, 0, 0, 11])
    (first := 9) (rest := [11]) rfl f3 (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) ?_
  refine frameCharge (size := 20) (frameData := [32, 20, 125, 0, 0, 72, 0, 0, 0, 0, 3, 5, 0, 0, 0,
      1, 0, 27, 78, 11])
    (first := 125) (rest := [72, 0, 0, 0, 0, 3, 5, 0, 0, 0, 1, 0, 27, 78,
        11]) rfl f4 (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) ?_
  refine frameCharge (size := 5) (frameData := [32, 5, 41, 0, 0, 111, 110, 101, 195, 169])
    (first := 41) (rest := [111, 110, 101, 195, 169]) rfl f5 (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) ?_
  exact .nil _

/-! ## Admission and readback -/

theorem schema_compact :
    BodyCompression.Internal.compactSource 32 (feather.slice 16 168) = true := by
  decide +kernel

theorem record_compact :
    BodyCompression.Internal.compactSource 32 (feather.slice 192 224) = true := by
  decide +kernel

theorem body_compact :
    BodyCompression.Internal.compactSource 32 (feather.slice (184 + 232) 144) = true := by
  decide +kernel

theorem names_fit :
    (expected.fields.map (·.name.utf8ByteSize)).sum ≤ ({} : Zstd.Limits).schemaNameBytes := by
  decide +kernel

theorem plans_fit : (∀ plan ∈ plans,
      Internal.wireCharge plan + plan.expandedLength ≤ ({} : Zstd.Limits).bufferBytes) ∧
    (plans.map Internal.wireCharge).sum ≤ ({} : Zstd.Limits).compressedBytes := by
  decide +kernel

private theorem envelope_184 : readEnvelope {} feather 184 = .ok (.metadata 224) := by
  have e := ZstdObservation.envelope
  split at e
  · rename_i size h
    simp only [beq_iff_eq] at e
    rw [h, e]
  · exact absurd e Bool.false_ne_true

private theorem metadata_read :
    readMetadata {} expected.fields (feather.slice 192 224) = .ok metadata := by
  have e := ZstdObservation.record
  split at e
  · rename_i found h
    simp only [decide_eq_true_eq] at e
    rw [h, e]
  · exact absurd e Bool.false_ne_true

/-- Every record witness of the fixture's block is admitted, declaratively. -/
theorem record_fits {schemaSize : Nat} {fields : List Field} {rows : List Row}
    (sized : schemaSize = 168) (named : fields = expected.fields)
    (record : RecordWire {} feather schemaSize fields ⟨184, 232, 144⟩ rows) :
    RecordFits {} feather ⟨184, 232, 144⟩ record.metadataSize record.observed := by
  subst sized named
  have size : record.metadataSize = 224 := by
    have e := record.envelope
    rw [show ({} : Zstd.Limits).observation.ipc = {} from rfl, envelope_184] at e
    simp only [Except.ok.injEq, Envelope.metadata.injEq] at e
    exact e.symm
  have fields := record.fieldsExact
  have metadataEq : record.observed.metadata = metadata := by
    have e : readMetadata {} expected.fields (feather.slice 192 224) =
        .ok record.observed.metadata := by
      simpa [size, fields] using record.batch.metadataExact
    rw [metadata_read] at e
    exact (Except.ok.inj e).symm
  have buffersWire := record.batch.buffersWire
  rw [metadataEq] at buffersWire
  have plansEq : record.observed.buffers.map (·.plan) = plans :=
    BuffersWire.plans_of_planBuffers buffersWire planned
  obtain ⟨perPlan, total⟩ := plans_fit
  refine ⟨size ▸ record_compact, body_compact, ?_, ?_, ?_⟩
  · intro buffer member
    have planMember : buffer.plan ∈ plans := plansEq ▸ List.mem_map_of_mem member
    rw [(buffersWire.exact buffer member).2.2.1]
    exact perPlan buffer.plan planMember
  · rw [show record.observed.buffers.map (Internal.wireCharge ·.plan) =
        (record.observed.buffers.map (·.plan)).map Internal.wireCharge by
      rw [List.map_map]; rfl, plansEq]
    exact total
  · intro found other
    rw [plansEq] at other
    rw [PlansCharge.unique other charge]
    exact work_fits

/-- Readback of the pinned fixture from the declarative whole-file
completeness theorem. -/
theorem readback : readFile {} feather = .ok expected := by
  obtain ⟨wire⟩ := ZstdObservation.rel
  have hIdx := ZstdObservation.index
  split at hIdx
  · rename_i idx hRead
    simp only [decide_eq_true_eq] at hIdx
    obtain ⟨hEnd, hBlocks, hFields⟩ := hIdx
    obtain ⟨hSpan, hFooter, hEnvelope, _⟩ := readIndex_exact hRead
    have spans : wire.span = idx.span := Except.ok.inj (wire.footerSpan.symm.trans hSpan)
    have footer : wire.footer = idx.footer := by
      have e := wire.footerRead
      rw [spans, hFooter] at e
      exact (Except.ok.inj e).symm
    have schemaSize : wire.schema.size = 168 := by
      have e := wire.schema.envelope
      rw [hEnvelope, hEnd] at e
      simp only [Except.ok.injEq, Envelope.metadata.injEq] at e
      omega
    refine readFile_complete_of_charge wire ⟨?_, ?_⟩ ?_
    · rw [schemaSize]; exact schema_compact
    · rw [footer, hFields]; exact names_fit
    · intro block member rows record
      rw [footer, hBlocks] at member
      simp only [List.mem_singleton] at member
      subst member
      exact record_fits schemaSize (by rw [footer, hFields]) record
  · exact absurd hIdx Bool.false_ne_true

end Silmaril.Proofs.Formats.Feather.V2.ZstdReadback
