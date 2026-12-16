module

public import Silmaril.Formats.Feather.V2.Dictionary.Framing.Defs
import Silmaril.Proofs.Formats.Feather.V2.Dictionary.Framing.Metadata
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.FileReader.Thms
import Silmaril.Prelude.Bytes.Thms
import Init.Data.List.Sort.Lemmas

namespace Silmaril.Proofs.Formats.Feather.V2.Dictionary.Framing

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.File
open Silmaril.Formats.Feather.V2.Dictionary
open Silmaril.Formats.Feather.V2.Dictionary.Framing
open File.Internal (openFooter checkSchema checkSchemaWith checkLayoutWith checkEos)
open Delta (physicalLayout)
open Delta.Internal (checkLayout)
open FileReader (FooterSpan BlocksFit)

variable {lim : File.Limits} {input : KBytes} {span : FooterSpan input}
  {start size cursor : Nat} {f expected : Dictionary.Field}
  {limits : Delta.Limits} {foot : DeltaFileFooter}

public theorem open_eq (w : Trailer lim input span) :
    openFooter lim input = .ok ⟨span, w.wire⟩ := by
  have extent := span.extent
  have room := w.room
  have positive := span.positive
  have offset : input.len - 10 - span.length = span.start := by omega
  have read : FileReader.readFooterSpan lim.ipc input = .ok span := by
    simp (disch := omega) [FileReader.readFooterSpan, span.source, w.leading, w.padding, w.trailing,
      w.lengthWord, Nat.not_le.mpr w.signed, Nat.not_lt.mpr w.cap, offset, span.aligned,
      ite_eq_right, dite_eq_right]
  simp [openFooter, w.wire, w.tree, read, Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem wire_limit (short : lim.wireBytes < input.len) :
    openFooter lim input = .error .wireLimit := by
  simp [openFooter, Nat.not_le.mpr short]
  rfl

public theorem schema_result (wf : input.wf = true) (w : Leading lim.ipc input size f) :
    checkSchema lim input start expected =
      if 16 + size + 8 > start then .error (.schema (.malformed .truncated))
      else if f ≠ expected then .error (.schema (.malformed .schemaOrder))
      else .ok (16 + size) := by
  have env := (readEnvelope_iff _ _ _ _ wf).mpr w.envelope
  simp only [checkSchema, checkSchemaWith, env, leading_eq w, Except.mapError, bind, Except.bind]
  split <;> rfl

private theorem layout_ok {R E : Type} (eos : Nat → Silmaril.Formats.Arrow.Error → E) (bad : R → Nat → Silmaril.Formats.Arrow.Error → E)
    (bs : List (R × FileBlock)) (w : BlocksFit start cursor (bs.map Prod.snd)) :
    checkLayoutWith eos bad start cursor bs = .ok ⟨w⟩ := by
  induction bs generalizing cursor with
  | nil => simp [checkLayoutWith, show cursor + 8 = start from w]
  | cons a bs ih =>
    obtain ⟨role, b⟩ := a
    obtain ⟨h1, h2, h3, h4, h5, h6, tail⟩ := w
    rw [checkLayoutWith, dite_eq_left ⟨h1, h2, h3, h4, h5, h6⟩, ih tail]
    rfl

public theorem layout_eq (w : BlocksFit start cursor ((physicalLayout foot).map Prod.snd)) :
    checkLayout start cursor foot = .ok ⟨w⟩ := by
  exact layout_ok _ _ _ w

public theorem layout_error {e : Delta.OpenError} (bad : BreakAt start cursor (physicalLayout foot) e) :
    checkLayout start cursor foot = .error e := by
  unfold checkLayout
  generalize physicalLayout foot = bs at *
  induction bad with
  | terminal h => rw [checkLayoutWith, dite_eq_right h]
  | dictionary h | record h =>
    unfold FitsHere at h
    rw [checkLayoutWith, dite_eq_right h]
    rfl
  | more h _ ih =>
    unfold FitsHere at h
    rw [checkLayoutWith, dite_eq_left h, ih]
    rfl

public theorem physical_order (w : BlocksFit start cursor ((physicalLayout foot).map Prod.snd)) :
    let blocks := (physicalLayout foot).map Prod.snd
    blocks.Perm (foot.base :: (foot.deltas ++ foot.records)) ∧
      blocks.Pairwise (fun a b => a.endOffset ≤ b.offset) := by
  refine ⟨?_, w.block_order⟩
  unfold Delta.physicalLayout
  refine ((List.merge_perm_append (le := _)).map Prod.snd).trans ?_
  refine (((List.mergeSort_perm _ _).append_right _).map Prod.snd).trans ?_
  rw [List.map_append, List.map_map, List.map_map]
  change (((foot.base :: foot.deltas).zipIdx.map Prod.fst) ++
    (foot.records.zipIdx.map Prod.fst)).Perm _
  simp [List.zipIdx_map_fst]

public theorem eos_iff (wf : input.wf = true) :
    checkEos lim input start = .ok () ↔ EnvelopeWire lim.ipc input.toList (start - 8) .eos := by
  rw [← readEnvelope_iff _ _ _ _ wf]
  simp only [checkEos]
  cases readEnvelope lim.ipc input (start - 8) with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok env => cases env <;> simp [Except.mapError, bind, Except.bind, pure, Except.pure]

public theorem bad_marker (aligned : (start - 8) % 8 = 0) (room : start - 8 + 8 ≤ input.len)
    (zero : input.read (start - 8) 4 = 0) :
    checkEos lim input start = .error (.eos (start - 8) (.malformed .continuation)) := by
  simp [checkEos, readEnvelope, readPrefix, aligned, Nat.not_lt.mpr room, zero, Except.mapError,
    bind, Except.bind]

public theorem vector (w : Trailer lim input span)
    (v : FooterAt lim.ipc (input.slice span.start span.length) foot) :
    ∃ u : Updates.FooterVector lim.ipc input (foot.base :: foot.deltas),
      u.span = span ∧ u.root = v.head.root ∧ u.first = v.head.first := by
  have c := v.head.count
  refine ⟨⟨span, w.trailing, w.lengthWord, w.signed, v.head.root, v.head.first,
    ⟨c.source, c.budget, c.root, c.layout, c.shape, c.version, v.head.custom⟩,
    c.vector, v.dictionaries⟩, rfl, rfl, rfl⟩

public theorem structural (w : FileAt limits input foot) :
    openFooter limits.file input = .ok ⟨w.span, w.trailer.wire⟩ ∧
    Dictionary.readDeltaFileFooter limits.file.ipc limits.deltas
      (input.slice w.span.start w.span.length) = .ok foot ∧
    checkSchema limits.file input w.span.start foot.field = .ok (16 + w.size) ∧
    checkLayout w.span.start (16 + w.size) foot = .ok ⟨w.fits⟩ ∧
    checkEos limits.file input w.span.start = .ok () := by
  refine ⟨open_eq w.trailer, footer_eq w.footer w.deltas w.records, ?_, layout_eq w.fits,
    (eos_iff w.span.source).mpr w.eos⟩
  simp [schema_result w.span.source w.leading, Nat.not_lt.mpr w.room]

private theorem before_eos {bs : List FileBlock} (w : BlocksFit start cursor bs) :
    cursor + 8 ≤ start ∧ ∀ b ∈ bs, b.endOffset + 8 ≤ start := by
  induction bs generalizing cursor with
  | nil => exact ⟨Nat.le_of_eq w, by simp⟩
  | cons b bs ih =>
    obtain ⟨off, _, _, _, _, _, tail⟩ := w
    obtain ⟨bound, rest⟩ := ih tail
    have advance : cursor ≤ b.endOffset := by unfold FileBlock.endOffset; omega
    exact ⟨by omega, List.forall_mem_cons.mpr ⟨bound, rest⟩⟩

public theorem windows (w : FileAt limits input foot) {b : FileBlock}
    (mem : b ∈ foot.base :: (foot.deltas ++ foot.records)) :
    let body := b.offset + b.metadataLength
    16 + w.size ≤ b.offset ∧ b.offset % 8 = 0 ∧
      8 ≤ b.metadataLength ∧ b.metadataLength % 8 = 0 ∧ b.bodyLength % 8 = 0 ∧
      b.endOffset + 8 ≤ w.span.start ∧
      (input.slice b.offset b.metadataLength).toList = (input.toList.drop b.offset).take b.metadataLength ∧
      (input.slice body b.bodyLength).toList = (input.toList.drop body).take b.bodyLength := by
  have member := (physical_order w.fits).1.mem_iff.mpr mem
  obtain ⟨lower, aligned, minimum, width, body, _⟩ := w.fits.block_range member
  have bound := (before_eos w.fits).2 b member
  have extent := w.span.extent
  have inside : b.offset + b.metadataLength + b.bodyLength ≤ input.len := by
    unfold FileBlock.endOffset at bound
    omega
  exact ⟨lower, aligned, minimum, width, body, bound,
    KBytes.toList_slice _ _ _ w.span.source (by omega), KBytes.toList_slice _ _ _ w.span.source inside⟩

end Silmaril.Proofs.Formats.Feather.V2.Dictionary.Framing
