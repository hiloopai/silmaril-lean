module

public import Silmaril.Formats.Arrow.BodyCompression.Defs
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Formats.Compression.Zstd.CheckedFrame.Huffman.Thms
import Silmaril.Prelude.Bytes.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.BodyCompression
open Silmaril.Formats.Arrow.BodyCompression.Internal
open Silmaril.Formats.Compression.Zstd.CheckedFrame

theorem framePrefix_exact (body : KBytes) (wire : Buffer) (source : body.wf = true)
    (extent : (payloadSpan wire).offset + (payloadSpan wire).length ≤ body.len) :
    framePrefix body wire = (payload body wire).toList.take (frameHeaderLength body wire) := by
  unfold framePrefix payload
  rw [KBytes.toList_slice _ _ _ source
      (Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left ..) _) extent),
    KBytes.toList_slice _ _ _ source extent, List.take_take, Nat.min_comm]

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

theorem readLengthPrefix_sound {body : KBytes} {wire : Buffer} {length : LengthPrefix}
    (success : readLengthPrefix body wire = .ok length) :
    length.Wire body wire := by
  by_cases zero : wire.length = 0
  · simp [readLengthPrefix, zero] at success
    subst length
    exact zero
  by_cases short : wire.length < 8
  · simp [readLengthPrefix, zero, short] at success
  have enough := Nat.le_of_not_gt short
  cases read : body.readLE wire.offset 8 with
  | none => simp [readLengthPrefix, zero, short, read] at success
  | some word =>
    by_cases literal : word = 2^64 - 1
    · simp [readLengthPrefix, zero, short, read, literal] at success
      subst length
      exact ⟨enough, literal ▸ read⟩
    by_cases negative : word ≥ 2^63
    · simp [readLengthPrefix, zero, short, read, literal, negative] at success
    simp [readLengthPrefix, zero, short, read, literal, negative] at success
    subst length
    exact ⟨enough, Nat.lt_of_not_ge negative, read⟩

private theorem planBuffer_sound {body : KBytes} {wire : Buffer} {plan : BufferPlan}
    (success : planBuffer body wire = .ok plan) :
    plan.wire = wire ∧ EncodingWire body wire plan.encoding := by
  unfold planBuffer at success
  cases read : readLengthPrefix body wire with
  | error cause => simp [read, Except.map] at success
  | ok length =>
    simp [read, Except.map] at success
    subst plan
    exact ⟨rfl, by cases length <;> exact readLengthPrefix_sound read⟩

private theorem planBuffers_sound {body : KBytes} {wires : List Buffer}
    {plans : List BufferPlan} {index : Nat} (success : planBuffers body index wires = .ok plans) :
    plans.map BufferPlan.wire = wires ∧
      ∀ plan ∈ plans, EncodingWire body plan.wire plan.encoding := by
  induction wires generalizing plans index with
  | nil => cases success; simp
  | cons wire rest ih =>
    rw [planBuffers] at success
    obtain ⟨head, headOk, success⟩ := bind_ok success
    obtain ⟨tail, tailOk, success⟩ := bind_ok success
    cases success
    obtain ⟨wireEq, encoding⟩ := planBuffer_sound (mapError_ok headOk)
    obtain ⟨wiresEq, encodings⟩ := ih tailOk
    refine ⟨by simp [wireEq, wiresEq], ?_⟩
    intro plan member
    rcases List.mem_cons.mp member with rfl | member
    · exact wireEq ▸ encoding
    · exact encodings plan member

theorem pack_sound (bytes : List UInt8) :
    (pack bytes).wf = true ∧ (pack bytes).toList = bytes := by
  rw [pack]
  split
  · exact ⟨rfl, KBytes.unpack_leVal bytes⟩
  · have hl : (bytes.take (bytes.length / 2)).length < bytes.length := by
      simp [List.length_take]; omega
    have hr : (bytes.drop (bytes.length / 2)).length < bytes.length := by
      simp [List.length_drop]; omega
    obtain ⟨wfL, listL⟩ := pack_sound (bytes.take (bytes.length / 2))
    obtain ⟨wfR, listR⟩ := pack_sound (bytes.drop (bytes.length / 2))
    exact ⟨KBytes.wf_append wfL wfR, by rw [KBytes.toList_append, listL, listR, List.take_append_drop]⟩
termination_by bytes.length

private theorem expandBuffer_sound {limits : BodyCompression.Limits} {body : KBytes}
    {plan : BufferPlan} {buffer : ExpandedBuffer} (source : body.wf = true)
    (extent : plan.wire.offset + plan.wire.length ≤ body.len)
    (encoding : EncodingWire body plan.wire plan.encoding)
    (success : expandBuffer limits body plan = .ok buffer) :
    buffer.plan = plan ∧ BufferWire limits body buffer := by
  obtain ⟨wire, mode⟩ := plan
  cases mode with
  | empty =>
    simp [expandBuffer] at success
    subst buffer
    exact ⟨rfl, encoding, rfl, rfl, rfl⟩
  | literal =>
    simp [expandBuffer] at success
    subst buffer
    have enough : 8 ≤ wire.length := encoding.1
    have bound : wire.offset + 8 + (wire.length - 8) ≤ body.len := by
      change wire.offset + wire.length ≤ body.len at extent
      omega
    exact ⟨rfl, encoding, KBytes.wf_slice _ _ _ source bound, KBytes.len_slice _ _ _,
      KBytes.toList_slice _ _ _ source bound⟩
  | zstd declared =>
    have enough : 8 ≤ wire.length := encoding.1
    have bound : wire.offset + 8 + (wire.length - 8) ≤ body.len := by
      change wire.offset + wire.length ≤ body.len at extent
      omega
    simp only [expandBuffer] at success
    obtain ⟨bytes, decodeOk, success⟩ := bind_ok success
    split at success
    · rename_i lengthEq
      cases success
      obtain ⟨wf, exactBytes⟩ := pack_sound bytes
      obtain ⟨header, frame, _, _, window⟩ := Huffman.decode_sound (mapError_ok decodeOk)
      rw [payload, payloadSpan, KBytes.len_slice, KBytes.toList_slice _ _ _ source bound] at frame
      refine ⟨rfl, encoding, wf, ?_, header, ?_, window⟩
      · rw [← KBytes.length_toList _ wf, exactBytes]
        exact lengthEq
      · simpa only [exactBytes] using frame
    · contradiction

private theorem expandBuffers_sound {limits : BodyCompression.Limits} {body : KBytes}
    {plans : List BufferPlan} {buffers : List ExpandedBuffer} {index : Nat}
    (source : body.wf = true)
    (valid : ∀ plan ∈ plans, plan.wire.offset + plan.wire.length ≤ body.len ∧
      EncodingWire body plan.wire plan.encoding)
    (success : expandBuffers limits body index plans = .ok buffers) :
    buffers.map ExpandedBuffer.plan = plans ∧ ∀ buffer ∈ buffers, BufferWire limits body buffer := by
  induction plans generalizing buffers index with
  | nil => cases success; simp
  | cons plan rest ih =>
    rw [expandBuffers] at success
    obtain ⟨head, headOk, success⟩ := bind_ok success
    obtain ⟨tail, tailOk, success⟩ := bind_ok success
    cases success
    obtain ⟨extent, encoding⟩ := valid plan (by simp)
    obtain ⟨planEq, headWire⟩ := expandBuffer_sound source extent encoding (mapError_ok headOk)
    obtain ⟨plansEq, tailWire⟩ := ih (fun p hp => valid p (List.mem_cons_of_mem _ hp)) tailOk
    refine ⟨by simp [planEq, plansEq], ?_⟩
    intro buffer member
    rcases List.mem_cons.mp member with rfl | member
    · exact headWire
    · exact tailWire buffer member

theorem readColumnsUsing_sound {Buffer : Type} {bytes : Buffer → KBytes} {fields : List Field} {nodes : List FieldNode}
    {buffers : List Buffer} {columns : List Column} {index : Nat}
    (success : readColumnsUsing bytes index fields nodes buffers = .ok columns) :
    ColumnsWireUsing bytes fields nodes buffers columns := by
  induction fields generalizing index nodes buffers columns with
  | nil => cases nodes <;> cases buffers <;> simp_all [readColumnsUsing, ColumnsWireUsing]
  | cons field fields ih =>
    cases nodes with
    | nil => simp [readColumnsUsing] at success
    | cons node nodes =>
      rw [readColumnsUsing] at success
      cases next : nextColumnUsing bytes field.type buffers with
      | none => simp [next] at success
      | some pair =>
        obtain ⟨physical, rest⟩ := pair
        rw [next] at success
        obtain ⟨column, columnOk, success⟩ := bind_ok success
        obtain ⟨tail, tailOk, success⟩ := bind_ok success
        cases success
        exact ⟨physical, rest, next, (Body.readColumn_iff ..).mp (mapError_ok columnOk), ih tailOk⟩

private theorem cells_length {physical : Body.ColumnBuffers} {indices : List Nat} {values : Column}
    (wire : Body.CellsWire physical indices values) : values.length = indices.length := by
  induction indices generalizing values with
  | nil => cases values <;> simp_all [Body.CellsWire]
  | cons index tail ih =>
    cases values with
    | nil => exact False.elim wire
    | cons value values => exact congrArg Nat.succ (ih wire.2)

theorem columns_shape {Buffer : Type} {bytes : Buffer → KBytes}
    {fields : List Field} {nodes : List FieldNode} {buffers : List Buffer}
    {columns : List Column} {rows : Nat}
    (wire : ColumnsWireUsing bytes fields nodes buffers columns)
    (lengths : ∀ pair ∈ fields.zip nodes, pair.2.length = rows) :
    columns.length = fields.length ∧ ∀ column ∈ columns, column.length = rows := by
  induction fields generalizing nodes buffers columns with
  | nil => cases nodes <;> cases buffers <;> cases columns <;> simp_all [ColumnsWireUsing]
  | cons field fields ih =>
    cases nodes with
    | nil => exact False.elim wire
    | cons node nodes =>
      cases columns with
      | nil => exact False.elim wire
      | cons column columns =>
        obtain ⟨physical, rest, _, columnWire, restWire⟩ := wire
        have head : column.length = rows := by
          have n : node.length = rows := lengths (field, node) (by simp)
          exact (cells_length columnWire.2.2.1).trans (by simpa using n)
        obtain ⟨count, tail⟩ := ih restWire (fun pair member =>
          lengths pair (by simp [member]))
        exact ⟨congrArg Nat.succ count, fun value member =>
          (List.mem_cons.mp member).elim (fun eq => eq.symm ▸ head) (tail value)⟩

theorem expandPrepared_sound {limits : BodyCompression.Limits} {body : KBytes} {wires : List Buffer}
    {prepared : Prepared} {buffers : List ExpandedBuffer}
    (source : body.wf = true) (layout : BuffersFit body.len 0 wires)
    (preparedOk : prepareBuffers limits body wires = .ok prepared)
    (buffersOk : expandBuffers limits body 0 prepared.plans = .ok buffers) :
    BuffersWire limits body wires buffers ∧
      (buffers.map (·.bytes.len)).sum = (prepared.plans.map BufferPlan.expandedLength).sum := by
  unfold prepareBuffers at preparedOk
  obtain ⟨plans, plansOk, preparedOk⟩ := bind_ok preparedOk
  obtain ⟨expansionCheck, expansionOk, preparedOk⟩ := bind_ok preparedOk
  obtain ⟨work, _, preparedOk⟩ := bind_ok preparedOk
  obtain ⟨compressed, _, preparedOk⟩ := bind_ok preparedOk
  cases preparedOk
  cases expansionCheck
  obtain ⟨wireOrder, encodings⟩ := planBuffers_sound plansOk
  have admissible (plan : BufferPlan) (member : plan ∈ plans) :
      plan.wire.offset + plan.wire.length ≤ body.len ∧ EncodingWire body plan.wire plan.encoding := by
    have onWire : plan.wire ∈ wires := wireOrder ▸ List.mem_map_of_mem member
    exact ⟨(layout.mem_fits onWire).2.2, encodings plan member⟩
  obtain ⟨planOrder, exactBuffers⟩ := expandBuffers_sound source admissible buffersOk
  have order : buffers.map (·.plan.wire) = wires := by
    rw [← wireOrder, ← planOrder, List.map_map]
    rfl
  have actual : buffers.map (·.bytes.len) = plans.map BufferPlan.expandedLength := by
    rw [← planOrder, List.map_map]
    apply List.map_congr_left
    intro buffer member
    exact (exactBuffers buffer member).2.2.1
  have aggregate : (plans.map BufferPlan.expandedLength).sum ≤ limits.expandedBytes := by
    apply Nat.le_of_not_gt
    intro exceeded
    simp [checkExpansion, exceeded] at expansionOk
  exact ⟨⟨source, layout, order, exactBuffers, by rwa [actual]⟩, congrArg List.sum actual⟩

theorem buffers_buffer_at {limits : BodyCompression.Limits} {body : KBytes} {wires : List Buffer}
    {buffers : List ExpandedBuffer} (checked : BuffersWire limits body wires buffers)
    {index : Nat} {wire : Buffer} (selected : wires[index]? = some wire) :
    ∃ buffer, buffers[index]? = some buffer ∧ buffer.plan.wire = wire ∧
      BufferWire limits body buffer ∧
      (body.slice wire.offset wire.length).toList = (body.toList.drop wire.offset).take wire.length := by
  have position := congrArg (fun (descriptors : List Buffer) => descriptors[index]?) checked.descriptors
  rw [selected, List.getElem?_map] at position
  cases found : buffers[index]? with
  | none => simp [found] at position
  | some buffer =>
    have wireEq : buffer.plan.wire = wire := by simpa [found] using position
    exact ⟨buffer, rfl, wireEq, checked.exact buffer (List.mem_of_getElem? found),
      KBytes.toList_slice body wire.offset wire.length checked.source
        (checked.layout.mem_fits (List.mem_of_getElem? selected)).2.2⟩

theorem decodePrepared_sound {limits : BodyCompression.Limits} {fields : List Field}
    {metadata : Metadata} {schema record body : KBytes} {prepared : Prepared} {observed : Observed}
    (schemaOk : readSchema limits.observation.ipc schema = .ok fields)
    (metadataOk : readMetadata limits.observation.ipc fields record = .ok metadata)
    (cap : body.len ≤ limits.observation.ipc.bodyBytes)
    (preparedOk : prepare limits fields metadata body = .ok prepared)
    (decoded : decodePrepared limits fields metadata body prepared = .ok observed) :
    BatchWire limits schema record body observed ∧ observed.fields = fields ∧
    observed.metadata = metadata ∧
    (observed.buffers.map (·.bytes.len)).sum = (prepared.plans.map BufferPlan.expandedLength).sum := by
  unfold prepare at preparedOk
  obtain ⟨_, extentOk, preparedOk⟩ := bind_ok preparedOk
  obtain ⟨_, _, preparedOk⟩ := bind_ok preparedOk
  obtain ⟨bodyCheck, bodyOk, preparedOk⟩ := bind_ok preparedOk
  obtain ⟨frame, layoutOk, preparedOk⟩ := bind_ok preparedOk
  obtain ⟨budget, budgetOk, preparedOk⟩ := bind_ok preparedOk
  unfold decodePrepared at decoded
  obtain ⟨buffers, buffersOk, decoded⟩ := bind_ok decoded
  obtain ⟨columns, columnsOk, decoded⟩ := bind_ok decoded
  cases decoded
  cases budget
  cases bodyCheck
  have source : body.wf = true := by
    have bodyValid := mapError_ok bodyOk
    unfold checkBodySource at bodyValid
    split at bodyValid <;> first | assumption | contradiction
  have extentValid := mapError_ok extentOk
  have ⟨extent, align⟩ : metadata.bodyLength = body.len ∧ body.len % 8 = 0 := by
    unfold checkBodyExtent at extentValid
    split at extentValid
    · contradiction
    split at extentValid
    · contradiction
    simp_all
  have layout := (validateBatch_iff fields metadata.batch body).mp ⟨frame, mapError_ok layoutOk⟩
  obtain ⟨buffersWire, expandedExact⟩ :=
    expandPrepared_sound source layout.2.2.2 preparedOk buffersOk
  exact ⟨⟨schemaOk, metadataOk, source, extent, align, cap, layout, mapError_ok budgetOk,
    buffersWire.descriptors, buffersWire.exact, buffersWire.expandedBound, readColumnsUsing_sound columnsOk⟩,
    rfl, rfl, expandedExact⟩

theorem readBuffers_sound {limits : BodyCompression.Limits} {declared : Nat} {body : KBytes}
    {wires : List Buffer} {buffers : List ExpandedBuffer}
    (success : BodyCompression.readBuffers limits declared body wires = .ok buffers) :
    BuffersWire limits body wires buffers := by
  unfold BodyCompression.readBuffers at success
  dsimp only at success
  split at success
  · contradiction
  split at success
  · contradiction
  obtain ⟨_, _, success⟩ := bind_ok success
  obtain ⟨_, _, success⟩ := bind_ok success
  obtain ⟨_, bodyOk, success⟩ := bind_ok success
  have valid := mapError_ok bodyOk
  have source : body.wf = true := by
    unfold checkBodySource at valid
    split at valid <;> first | assumption | contradiction
  split at success
  · rename_i layout
    obtain ⟨prepared, preparedOk, decoded⟩ := bind_ok success
    exact (expandPrepared_sound source layout preparedOk decoded).1
  · contradiction

theorem readBatch_sound {limits : BodyCompression.Limits} {schema record body : KBytes} {observed : Observed}
    (success : BodyCompression.readBatch limits schema record body = .ok observed) :
    BatchWire limits schema record body observed := by
  unfold BodyCompression.readBatch at success
  obtain ⟨_, sizesOk, success⟩ := bind_ok success
  obtain ⟨fields, schemaOk, success⟩ := bind_ok success
  obtain ⟨metadata, metadataOk, success⟩ := bind_ok success
  obtain ⟨prepared, preparedOk, decoded⟩ := bind_ok success
  have cap : body.len ≤ limits.observation.ipc.bodyBytes := by
    unfold checkInputSizes at sizesOk
    split at sizesOk
    · contradiction
    split at sizesOk
    · contradiction
    split at sizesOk
    · contradiction
    omega
  unfold openSchema at schemaOk
  obtain ⟨_, _, schemaOk⟩ := bind_ok schemaOk
  obtain ⟨_, _, schemaOk⟩ := bind_ok schemaOk
  unfold openRecord at metadataOk
  obtain ⟨_, _, metadataOk⟩ := bind_ok metadataOk
  exact (decodePrepared_sound (mapError_ok schemaOk) (mapError_ok metadataOk) cap preparedOk decoded).1

theorem buffer_at {limits : BodyCompression.Limits} {schema record body : KBytes}
    {observed : Observed} (batch : BatchWire limits schema record body observed)
    {index : Nat} {wire : Buffer} (atIndex : observed.metadata.batch.buffers[index]? = some wire) :
    ∃ buffer, observed.buffers[index]? = some buffer ∧ buffer.plan.wire = wire ∧
      BufferWire limits body buffer ∧
      let raw := body.slice wire.offset wire.length
      raw.len = wire.length ∧ raw.toList = (body.toList.drop wire.offset).take wire.length := by
  have position := congrArg (fun (descriptors : List Buffer) => descriptors[index]?) batch.descriptorsExact
  rw [atIndex, List.getElem?_map] at position
  cases found : observed.buffers[index]? with
  | none => simp [found] at position
  | some buffer =>
    have wireEq : buffer.plan.wire = wire := by simpa [found] using position
    have member := List.mem_of_getElem? found
    let frame : BatchFrame observed.fields := ⟨observed.metadata.batch, body, batch.layout⟩
    exact ⟨buffer, rfl, wireEq, batch.exact buffer member,
      frame.buffer_exact batch.bodySource (List.mem_of_getElem? atIndex)⟩

end Silmaril.Proofs.Formats.Arrow.BodyCompression
