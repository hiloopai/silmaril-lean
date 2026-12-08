module

public import Silmaril.Formats.Arrow.BodyCompression.CodecEntry.Body.Defs
import Silmaril.Formats.Arrow.BodyCompression.CodecEntry.Thms
import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Thms
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Formats.Arrow.Metadata.Thms
import Silmaril.Prelude.Bytes.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.BodyCompression

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

private theorem expandedLength_eq (wire : Buffer) (mode : LengthPrefix) :
    Lz4Frame.Plan.expandedLength ⟨wire, mode⟩ = mode.expandedLength wire := by
  cases mode <;> rfl

/-! ## Soundness for a sound entry -/

private theorem expandAllWith_sound {entry : CodecEntry} (sound : entry.Sound) {body : KBytes}
    {plans : List EntryPlan} {buffers : List EntryExpanded} {index : Nat}
    (source : body.wf = true)
    (valid : ∀ plan ∈ plans, plan.wire.offset + plan.wire.length ≤ body.len ∧
      plan.lengthPrefix.Wire body plan.wire)
    (success : Internal.expandAllWith entry body index plans = .ok buffers) :
    buffers.map (·.plan) = plans ∧ ∀ buffer ∈ buffers,
      EntryBufferWire entry body buffer.plan.wire buffer.plan.lengthPrefix buffer.bytes := by
  induction plans generalizing index buffers with
  | nil => cases success; simp
  | cons plan rest ih =>
    rw [Internal.expandAllWith] at success
    obtain ⟨bytes, headOk, success⟩ := bind_ok success
    obtain ⟨tail, tailOk, success⟩ := bind_ok success
    cases success
    obtain ⟨inside, wired⟩ := valid plan (by simp)
    have head := expandWith_sound sound source inside wired (mapError_ok headOk)
    obtain ⟨plansEq, tailWire⟩ := ih (fun p h => valid p (List.mem_cons_of_mem _ h)) tailOk
    refine ⟨by simp [plansEq], ?_⟩
    intro buffer member
    rcases List.mem_cons.mp member with rfl | member
    · exact head
    · exact tailWire buffer member

theorem readBodyWith_sound {entry : CodecEntry} (sound : entry.Sound) {limits : BodyLimits}
    {declared : Nat} {body : KBytes} {wires : List Buffer} {buffers : List EntryExpanded}
    (success : readBodyWith entry limits declared body wires = .ok buffers) :
    EntryBodyWire entry limits declared body wires buffers := by
  unfold readBodyWith at success
  obtain ⟨plans, prepared, decoded⟩ := bind_ok success
  obtain ⟨source, extent, aligned, bodyBound, countBound, layout, descriptors, compressed,
    expanded, exactPlans⟩ := Lz4Frame.Internal.prepare_sound (mapError_ok prepared)
  have valid : ∀ plan ∈ plans, plan.wire.offset + plan.wire.length ≤ body.len ∧
      plan.lengthPrefix.Wire body plan.wire := by
    intro plan member
    have inWires : plan.wire ∈ wires := descriptors ▸ List.mem_map_of_mem member
    exact ⟨(BuffersFit.mem_fits layout inWires).2.2, (exactPlans plan member).1⟩
  obtain ⟨planEq, exact⟩ := expandAllWith_sound sound source valid decoded
  have lenOf : ∀ buffer ∈ buffers, buffer.bytes.len = buffer.plan.expandedLength := by
    intro buffer member
    rw [(exact buffer member).2.2.1, ← expandedLength_eq]
  have lengthEq : buffers.map (·.bytes.len) = plans.map Lz4Frame.Plan.expandedLength := by
    rw [← planEq, List.map_map, Function.comp_def]
    exact List.map_congr_left lenOf
  refine ⟨source, extent, aligned, bodyBound, countBound, layout, ?_, ?_, ?_, ?_⟩
  · rw [← descriptors, ← planEq, List.map_map]
    rfl
  · simpa only [← planEq, List.map_map, Function.comp_def] using compressed
  · exact lengthEq ▸ expanded
  · intro buffer member
    have inPlans : buffer.plan ∈ plans := planEq ▸ List.mem_map_of_mem member
    exact ⟨exact buffer member, lenOf buffer member ▸ (exactPlans buffer.plan inPlans).2⟩

private theorem bodyExtent_sound {declared actual : Nat}
    (success : Internal.checkBodyExtent declared actual = .ok ()) :
    declared = actual ∧ actual % 8 = 0 := by
  unfold Internal.checkBodyExtent at success
  split at success
  · contradiction
  split at success
  · contradiction
  · rename_i exact
    simpa using exact

theorem readPlainBody_sound {limits : BodyLimits} {declared : Nat} {body : KBytes}
    {wires : List Buffer} {buffers : List KBytes}
    (success : readPlainBody limits declared body wires = .ok buffers) :
    PlainBodyWire limits declared body wires buffers := by
  unfold readPlainBody at success
  split at success
  · contradiction
  rename_i bodyBound
  split at success
  · contradiction
  rename_i count
  have countBound : wires.length ≤ limits.buffers := by
    rw [List.length_take] at count
    omega
  obtain ⟨_, extentOk, success⟩ := bind_ok success
  obtain ⟨extent, aligned⟩ := bodyExtent_sound (mapError_ok extentOk)
  split at success
  · contradiction
  rename_i sourceOk
  split at success
  · rename_i layout
    exact ⟨by simpa using sourceOk, extent, aligned, Nat.le_of_not_gt bodyBound, countBound,
      layout, (Except.ok.inj success).symm⟩
  · contradiction

/-! ## Record dispatch -/

theorem readRecordBody_expanded {collection : CodecCollection} {limits : BodyLimits}
    {ipc : Silmaril.Formats.Arrow.Limits} {fields : List Field} {record body : KBytes} {codec : Nat}
    {buffers : List EntryExpanded} :
    readRecordBody collection limits ipc fields record body = .ok (.expanded codec buffers) ↔
      ∃ entry metadata, collection.lookup codec = some entry ∧
        readMetadataWith codec ipc fields record = .ok metadata ∧
        readBodyWith entry limits metadata.bodyLength body metadata.batch.buffers =
          .ok buffers := by
  constructor
  · intro success
    unfold readRecordBody at success
    cases hc : readBodyCodec ipc record with
    | error e => simp [hc, Except.mapError, bind, Except.bind] at success
    | ok slot =>
      cases slot with
      | none =>
        exfalso
        simp only [hc, Except.mapError, bind, Except.bind] at success
        cases hm : readMessage ipc record with
        | error e => simp [hm] at success
        | ok message =>
          rcases message with ⟨header, bodyLength⟩
          cases header with
          | schema _ => simp [hm, throw, throwThe, MonadExceptOf.throw] at success
          | recordBatch batch =>
            cases hp : readPlainBody limits bodyLength body batch.buffers <;>
              simp [hm, hp, pure, Except.pure] at success
      | some found =>
        simp only [hc, Except.mapError, bind, Except.bind] at success
        cases hl : collection.lookup found with
        | none => simp [hl, throw, throwThe, MonadExceptOf.throw] at success
        | some entry =>
          cases hm : readMetadataWith found ipc fields record with
          | error e => simp [hl, hm] at success
          | ok metadata =>
            cases hb : readBodyWith entry limits metadata.bodyLength body
                metadata.batch.buffers with
            | error e => simp [hl, hm, hb] at success
            | ok out =>
              simp only [hl, hm, hb, pure, Except.pure, Except.ok.injEq,
                BodyView.expanded.injEq] at success
              obtain ⟨rfl, rfl⟩ := success
              exact ⟨entry, metadata, hl, hm, hb⟩
  · rintro ⟨entry, metadata, hl, hm, hb⟩
    have hc := readBodyCodec_of_metadata hm
    simp [readRecordBody, hc, hl, hm, hb, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem readRecordBody_plain {collection : CodecCollection} {limits : BodyLimits}
    {ipc : Silmaril.Formats.Arrow.Limits} {fields : List Field} {record body : KBytes}
    {buffers : List KBytes} :
    readRecordBody collection limits ipc fields record body = .ok (.plain buffers) ↔
      ∃ batch bodyLength, readMessage ipc record = .ok ⟨.recordBatch batch, bodyLength⟩ ∧
        readPlainBody limits bodyLength body batch.buffers = .ok buffers := by
  constructor
  · intro success
    unfold readRecordBody at success
    cases hc : readBodyCodec ipc record with
    | error e => simp [hc, Except.mapError, bind, Except.bind] at success
    | ok slot =>
      cases slot with
      | none =>
        simp only [hc, Except.mapError, bind, Except.bind] at success
        cases hm : readMessage ipc record with
        | error e => simp [hm] at success
        | ok message =>
          rcases message with ⟨header, bodyLength⟩
          cases header with
          | schema _ => simp [hm, throw, throwThe, MonadExceptOf.throw] at success
          | recordBatch batch =>
            cases hp : readPlainBody limits bodyLength body batch.buffers with
            | error e => simp [hm, hp] at success
            | ok out =>
              simp only [hm, hp, pure, Except.pure, Except.ok.injEq,
                BodyView.plain.injEq] at success
              subst success
              exact ⟨batch, bodyLength, rfl, hp⟩
      | some found =>
        exfalso
        simp only [hc, Except.mapError, bind, Except.bind] at success
        cases hl : collection.lookup found with
        | none => simp [hl, throw, throwThe, MonadExceptOf.throw] at success
        | some entry =>
          cases hm : readMetadataWith found ipc fields record with
          | error e => simp [hl, hm] at success
          | ok metadata =>
            cases hb : readBodyWith entry limits metadata.bodyLength body
                metadata.batch.buffers <;> simp [hl, hm, hb, pure, Except.pure] at success
  · rintro ⟨batch, bodyLength, hm, hp⟩
    have hc := readBodyCodec_of_plain hm
    simp [readRecordBody, hc, hm, hp, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- With every entry of the collection sound, the checked dispatcher is sound. -/
theorem readRecordBody_sound {collection : CodecCollection}
    (sound : ∀ entry ∈ collection, entry.Sound) {limits : BodyLimits}
    {ipc : Silmaril.Formats.Arrow.Limits}
    {fields : List Field} {record body : KBytes} {view : BodyView}
    (success : readRecordBody collection limits ipc fields record body = .ok view) :
    RecordBodyWire collection limits ipc fields record body view := by
  cases view with
  | plain buffers =>
    obtain ⟨batch, bodyLength, hm, hp⟩ := readRecordBody_plain.mp success
    exact .plain hm (readPlainBody_sound hp)
  | expanded codec buffers =>
    obtain ⟨entry, metadata, hl, hm, hb⟩ := readRecordBody_expanded.mp success
    have member : entry ∈ collection := List.mem_of_find?_eq_some hl
    exact .entry hl hm (readBodyWith_sound (sound entry member) hb)

/-- The checked dispatcher rejects a named codec with no entry. -/
theorem readRecordBody_unsupported {collection : CodecCollection} {limits : BodyLimits}
    {ipc : Silmaril.Formats.Arrow.Limits} {fields : List Field} {record body : KBytes} {codec : Nat}
    (named : readBodyCodec ipc record = .ok (some codec))
    (missing : collection.lookup codec = none) :
    readRecordBody collection limits ipc fields record body = .error (.unsupportedCodec codec) := by
  simp [readRecordBody, named, missing, Except.mapError, bind, Except.bind, throw, throwThe,
    MonadExceptOf.throw]

/-- The codec of a witness is the one its record names. -/
theorem RecordBodyWire.codec {collection : CodecCollection} {limits : BodyLimits}
    {ipc : Silmaril.Formats.Arrow.Limits} {fields : List Field} {record body : KBytes}
    {view : BodyView}
    (wire : RecordBodyWire collection limits ipc fields record body view) :
    readBodyCodec ipc record = .ok (match view with
      | .plain _ => none
      | .expanded codec _ => some codec) := by
  cases wire with
  | plain hm _ => exact readBodyCodec_of_plain hm
  | entry _ hm _ => exact readBodyCodec_of_metadata hm

/-- A record naming a codec with no entry has no witness. -/
theorem RecordBodyWire.unsupported {collection : CodecCollection} {limits : BodyLimits}
    {ipc : Silmaril.Formats.Arrow.Limits} {fields : List Field} {record body : KBytes} {codec : Nat}
    (named : readBodyCodec ipc record = .ok (some codec))
    (missing : collection.lookup codec = none) {view : BodyView} :
    ¬ RecordBodyWire collection limits ipc fields record body view := by
  intro wire
  cases wire with
  | plain hm _ =>
    rw [readBodyCodec_of_plain hm] at named
    cases named
  | entry hl hm _ =>
    rw [readBodyCodec_of_metadata hm] at named
    cases named
    rw [hl] at missing
    cases missing

/-! ## The default LZ4_FRAME entry is the existing LZ4 body profile -/

private theorem inside_of {body : KBytes} {wires : List Buffer} {buffers : List EntryExpanded}
    (layout : BuffersFit body.len 0 wires) (descriptors : buffers.map (·.plan.wire) = wires)
    {buffer : EntryExpanded} (member : buffer ∈ buffers) :
    buffer.plan.wire.offset + buffer.plan.wire.length ≤ body.len :=
  (BuffersFit.mem_fits layout (descriptors ▸ List.mem_map_of_mem member)).2.2

theorem lz4_bodyWire_iff {limits : BodyLimits} {declared : Nat} {body : KBytes}
    {wires : List Buffer} {buffers : List EntryExpanded} :
    EntryBodyWire (lz4Entry limits) limits declared body wires buffers ↔
      Lz4Frame.BodyWire limits declared body wires buffers := by
  constructor
  · intro w
    refine ⟨w.source, w.extent, w.aligned, w.bodyBound, w.countBound, w.layout, w.descriptors,
      w.compressedBound, w.expandedBound, fun buffer member => ?_⟩
    have inside := inside_of w.layout w.descriptors member
    exact ⟨(lz4_bufferWire_iff w.source inside).2 (w.exact buffer member).1,
      (w.exact buffer member).2⟩
  · intro w
    refine ⟨w.source, w.extent, w.aligned, w.bodyBound, w.countBound, w.layout, w.descriptors,
      w.compressedBound, w.expandedBound, fun buffer member => ?_⟩
    have inside := inside_of w.layout w.descriptors member
    exact ⟨(lz4_bufferWire_iff w.source inside).1 (w.exact buffer member).1,
      (w.exact buffer member).2⟩

private theorem lz4_expandBuffer_plan {limits : BodyLimits} {body : KBytes} {plan : EntryPlan}
    {buffer : EntryExpanded} (ok : Lz4Frame.Internal.expandBuffer limits body plan = .ok buffer) :
    buffer = ⟨plan, buffer.bytes⟩ := by
  rcases plan with ⟨wire, mode⟩
  cases mode with
  | empty => cases ok; rfl
  | literal => cases ok; rfl
  | compressed size =>
    simp only [Lz4Frame.Internal.expandBuffer, bind, Except.bind] at ok
    split at ok
    · cases ok
    · cases ok; rfl

private theorem lz4_step {limits : BodyLimits} {body : KBytes} {plan : EntryPlan}
    {bytes : KBytes} (source : body.wf = true)
    (inside : plan.wire.offset + plan.wire.length ≤ body.len)
    (wired : plan.lengthPrefix.Wire body plan.wire) :
    Lz4Frame.Internal.expandBuffer limits body plan = .ok ⟨plan, bytes⟩ ↔
      expandWith (lz4Entry limits) body plan.wire plan.lengthPrefix = .ok bytes := by
  rcases plan with ⟨wire, mode⟩
  cases mode with
  | empty => simp [Lz4Frame.Internal.expandBuffer, expandWith]
  | literal => exact lz4_expand_iff source inside wired.1
  | compressed size => exact lz4_expand_iff source inside wired.1

private theorem lz4_expand_iff_list {limits : BodyLimits} {body : KBytes}
    {plans : List EntryPlan} {index : Nat} (source : body.wf = true)
    (valid : ∀ plan ∈ plans, plan.wire.offset + plan.wire.length ≤ body.len ∧
      plan.lengthPrefix.Wire body plan.wire) (buffers : List EntryExpanded) :
    Lz4Frame.Internal.expand limits body index plans = .ok buffers ↔
      Internal.expandAllWith (lz4Entry limits) body index plans = .ok buffers := by
  induction plans generalizing index buffers with
  | nil => simp [Lz4Frame.Internal.expand, Internal.expandAllWith]
  | cons plan rest ih =>
    have tail := fun buffers => ih (index := index + 1)
      (fun p h => valid p (List.mem_cons_of_mem _ h)) buffers
    obtain ⟨inside, wired⟩ := valid plan (by simp)
    have step := fun bytes => lz4_step (limits := limits) (bytes := bytes) source inside wired
    simp only [Lz4Frame.Internal.expand, Internal.expandAllWith]
    cases hw : expandWith (lz4Entry limits) body plan.wire plan.lengthPrefix with
    | ok bytes =>
      have hb := (step bytes).2 hw
      simp only [hb, Except.mapError, bind, Except.bind]
      cases ht : Lz4Frame.Internal.expand limits body (index + 1) rest with
      | error e =>
        cases ht' : Internal.expandAllWith (lz4Entry limits) body (index + 1) rest with
        | error e' => simp
        | ok out => exact absurd ((tail out).2 ht') (by simp [ht])
      | ok out =>
        rw [(tail out).1 ht]
        simp [pure, Except.pure]
    | error e =>
      cases hb : Lz4Frame.Internal.expandBuffer limits body plan with
      | ok buffer =>
        have shape := lz4_expandBuffer_plan hb
        rw [shape] at hb
        rw [(step buffer.bytes).1 hb] at hw
        cases hw
      | error e' => simp [Except.mapError, bind, Except.bind]

/-- The checked body reader under the default LZ4_FRAME entry succeeds
exactly when the existing LZ4 body reader does, with the same buffers. -/
theorem lz4_readBodyWith_iff {limits : BodyLimits} {declared : Nat} {body : KBytes}
    {wires : List Buffer} {buffers : List EntryExpanded} :
    readBodyWith (lz4Entry limits) limits declared body wires = .ok buffers ↔
      Lz4Frame.readBody limits declared body wires = .ok buffers := by
  unfold readBodyWith Lz4Frame.readBody
  cases hp : Lz4Frame.Internal.prepare limits declared body wires with
  | error e => simp [Except.mapError, bind, Except.bind]
  | ok plans =>
    obtain ⟨source, _, _, _, _, layout, descriptors, _, _, exactPlans⟩ :=
      Lz4Frame.Internal.prepare_sound hp
    have valid : ∀ plan ∈ plans, plan.wire.offset + plan.wire.length ≤ body.len ∧
        plan.lengthPrefix.Wire body plan.wire := by
      intro plan member
      have inWires : plan.wire ∈ wires := descriptors ▸ List.mem_map_of_mem member
      exact ⟨(BuffersFit.mem_fits layout inWires).2.2, (exactPlans plan member).1⟩
    simp only [Except.mapError, bind, Except.bind]
    exact (lz4_expand_iff_list source valid buffers).symm

theorem lz4_recordBodyWire_iff {limits : BodyLimits} {zstd : BodyCompression.Limits}
    {ipc : Silmaril.Formats.Arrow.Limits} {fields : List Field} {record body : KBytes}
    {buffers : List EntryExpanded} :
    RecordBodyWire (standardCodecs limits zstd) limits ipc fields record body
        (.expanded 0 buffers) ↔
      ∃ metadata, readLz4Metadata ipc fields record = .ok metadata ∧
        Lz4Frame.BodyWire limits metadata.bodyLength body metadata.batch.buffers buffers := by
  constructor
  · intro wire
    cases wire with
    | entry hl hm hb =>
      rw [lookup_lz4] at hl
      cases hl
      exact ⟨_, readMetadataWith_lz4 ▸ hm, lz4_bodyWire_iff.1 hb⟩
  · rintro ⟨metadata, hm, hb⟩
    exact .entry (lookup_lz4 limits zstd) (readMetadataWith_lz4 ▸ hm) (lz4_bodyWire_iff.2 hb)

theorem lz4_readRecordBody_iff {limits : BodyLimits} {zstd : BodyCompression.Limits}
    {ipc : Silmaril.Formats.Arrow.Limits} {fields : List Field} {record body : KBytes}
    {buffers : List EntryExpanded} :
    readRecordBody (standardCodecs limits zstd) limits ipc fields record body =
        .ok (.expanded 0 buffers) ↔
      ∃ metadata, readLz4Metadata ipc fields record = .ok metadata ∧
        Lz4Frame.readBody limits metadata.bodyLength body metadata.batch.buffers =
          .ok buffers := by
  rw [readRecordBody_expanded]
  constructor
  · rintro ⟨entry, metadata, hl, hm, hb⟩
    rw [lookup_lz4] at hl
    cases hl
    exact ⟨metadata, readMetadataWith_lz4 ▸ hm, lz4_readBodyWith_iff.1 hb⟩
  · rintro ⟨metadata, hm, hb⟩
    exact ⟨_, metadata, lookup_lz4 limits zstd, readMetadataWith_lz4 ▸ hm,
      lz4_readBodyWith_iff.2 hb⟩

/-! ## The default ZSTD entry and the existing ZSTD descriptor relation -/

private theorem encoding_roundtrip (encoding : Encoding) :
    encoding.lengthPrefix.zstdEncoding = encoding := by
  cases encoding <;> rfl

theorem zstd_bufferWire_toEntry {limits : BodyCompression.Limits} {body : KBytes}
    {buffer : ExpandedBuffer} (source : body.wf = true)
    (inside : buffer.plan.wire.offset + buffer.plan.wire.length ≤ body.len) :
    BufferWire limits body buffer ↔
      EntryBufferWire (zstdEntry limits) body buffer.plan.wire buffer.plan.encoding.lengthPrefix
        buffer.bytes := by
  rcases buffer with ⟨⟨wire, encoding⟩, bytes⟩
  have := zstd_bufferWire_iff (limits := limits) (mode := encoding.lengthPrefix) (bytes := bytes)
    source inside
  rw [encoding_roundtrip] at this
  exact this

/-- The existing ZSTD descriptor-list relation is the entry relation of
`zstdEntry` on every buffer, with the same body, layout, descriptor and
aggregate expansion obligations. -/
theorem zstd_buffersWire_iff {limits : BodyCompression.Limits} {body : KBytes}
    {wires : List Buffer} {buffers : List ExpandedBuffer} :
    BuffersWire limits body wires buffers ↔
      body.wf = true ∧ BuffersFit body.len 0 wires ∧ buffers.map (·.plan.wire) = wires ∧
        (∀ buffer ∈ buffers, EntryBufferWire (zstdEntry limits) body buffer.plan.wire
          buffer.plan.encoding.lengthPrefix buffer.bytes) ∧
        (buffers.map (·.bytes.len)).sum ≤ limits.expandedBytes := by
  have inside : body.wf = true → BuffersFit body.len 0 wires →
      buffers.map (·.plan.wire) = wires → ∀ buffer ∈ buffers,
        buffer.plan.wire.offset + buffer.plan.wire.length ≤ body.len :=
    fun _ layout descriptors buffer member =>
      (BuffersFit.mem_fits layout (descriptors ▸ List.mem_map_of_mem member)).2.2
  constructor
  · intro w
    refine ⟨w.source, w.layout, w.descriptors, fun buffer member => ?_, w.expandedBound⟩
    exact (zstd_bufferWire_toEntry w.source
      (inside w.source w.layout w.descriptors buffer member)).1 (w.exact buffer member)
  · rintro ⟨source, layout, descriptors, exact, bound⟩
    exact ⟨source, layout, descriptors, fun buffer member =>
      (zstd_bufferWire_toEntry source (inside source layout descriptors buffer member)).2
        (exact buffer member), bound⟩

private theorem zstd_expandBuffer_plan {limits : BodyCompression.Limits} {body : KBytes}
    {plan : BufferPlan} {buffer : ExpandedBuffer}
    (ok : Internal.expandBuffer limits body plan = .ok buffer) :
    buffer = ⟨plan, buffer.bytes⟩ := by
  rcases plan with ⟨wire, encoding⟩
  cases encoding with
  | empty => cases ok; rfl
  | literal => cases ok; rfl
  | zstd size =>
    simp only [Internal.expandBuffer, bind, Except.bind] at ok
    split at ok
    · cases ok
    · split at ok
      · cases ok; rfl
      · cases ok

private theorem zstd_step {limits : BodyCompression.Limits} {body : KBytes} {plan : BufferPlan}
    {bytes : KBytes} (source : body.wf = true)
    (inside : plan.wire.offset + plan.wire.length ≤ body.len)
    (wired : EncodingWire body plan.wire plan.encoding) :
    Internal.expandBuffer limits body plan = .ok ⟨plan, bytes⟩ ↔
      expandWith (zstdEntry limits) body plan.wire plan.encoding.lengthPrefix = .ok bytes := by
  rcases plan with ⟨wire, encoding⟩
  cases encoding with
  | empty => simp [Internal.expandBuffer, expandWith, Encoding.lengthPrefix]
  | literal =>
    exact zstd_expand_iff (mode := .literal) source inside wired.1
  | zstd size =>
    exact zstd_expand_iff (mode := .compressed size) source inside wired.1

/-- Each successful expansion by the existing ZSTD expander is the expansion
under `zstdEntry`, buffer by buffer. -/
theorem zstd_expandBuffers_toEntry {limits : BodyCompression.Limits} {body : KBytes}
    {plans : List BufferPlan} {index : Nat} {buffers : List ExpandedBuffer}
    (source : body.wf = true)
    (valid : ∀ plan ∈ plans, plan.wire.offset + plan.wire.length ≤ body.len ∧
      EncodingWire body plan.wire plan.encoding)
    (success : Internal.expandBuffers limits body index plans = .ok buffers) :
    Internal.expandAllWith (zstdEntry limits) body index (plans.map (·.toEntry)) =
      .ok (buffers.map (·.toEntry)) := by
  induction plans generalizing index buffers with
  | nil => cases success; rfl
  | cons plan rest ih =>
    rw [Internal.expandBuffers] at success
    obtain ⟨head, headOk, success⟩ := bind_ok success
    obtain ⟨tail, tailOk, success⟩ := bind_ok success
    cases success
    obtain ⟨inside, wired⟩ := valid plan (by simp)
    have headOk := mapError_ok headOk
    have shape := zstd_expandBuffer_plan headOk
    rw [shape] at headOk
    have hw := (zstd_step source inside wired).1 headOk
    have ht := ih (fun p h => valid p (List.mem_cons_of_mem _ h)) tailOk
    rw [shape]
    simp only [List.map_cons, Internal.expandAllWith]
    simp [BufferPlan.toEntry, ExpandedBuffer.toEntry, hw, ht, Except.mapError, bind,
      Except.bind, pure, Except.pure] at *

/-- Each successful expansion under `zstdEntry` of the plans is produced by
the existing ZSTD expander. -/
theorem zstd_expandBuffers_ofEntry {limits : BodyCompression.Limits} {body : KBytes}
    {plans : List BufferPlan} {index : Nat} {out : List EntryExpanded}
    (source : body.wf = true)
    (valid : ∀ plan ∈ plans, plan.wire.offset + plan.wire.length ≤ body.len ∧
      EncodingWire body plan.wire plan.encoding)
    (success : Internal.expandAllWith (zstdEntry limits) body index (plans.map (·.toEntry)) =
      .ok out) :
    ∃ buffers, Internal.expandBuffers limits body index plans = .ok buffers ∧
      buffers.map (·.toEntry) = out := by
  induction plans generalizing index out with
  | nil => cases success; exact ⟨[], rfl, rfl⟩
  | cons plan rest ih =>
    rw [List.map_cons, Internal.expandAllWith] at success
    obtain ⟨bytes, headOk, success⟩ := bind_ok success
    obtain ⟨tail, tailOk, success⟩ := bind_ok success
    cases success
    obtain ⟨inside, wired⟩ := valid plan (by simp)
    have hb := (zstd_step (limits := limits) source inside wired).2 (mapError_ok headOk)
    obtain ⟨buffers, ht, mapped⟩ := ih (fun p h => valid p (List.mem_cons_of_mem _ h)) tailOk
    refine ⟨⟨plan, bytes⟩ :: buffers, ?_, ?_⟩
    · simp [Internal.expandBuffers, hb, ht, Except.mapError, bind, Except.bind, pure,
        Except.pure]
    · rw [List.map_cons, mapped]
      rfl

end Silmaril.Proofs.Formats.Arrow.BodyCompression.CodecEntry.Body
