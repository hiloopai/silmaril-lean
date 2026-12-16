module

public import Silmaril.Formats.Feather.V2.Dictionary.Framing.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Prelude.Sector.Digits.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Dictionary.Framing

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1.FlatBuffers
open Silmaril.Formats.Feather.V1 (FBTable)
open Silmaril.Formats.Feather.V2.Temporal.Metadata (VectorAt EmptyVector TextAt MessageAt LongAt BlockAt)
open Silmaril.Formats.Feather.V2.Dictionary.Framing

-- Relate the shared FlatBuffers geometry to the private Arrow table operations.
variable {s : KBytes} {t : FBTable} {i width n pos : Nat} {limits : Limits}

private def view (v : FBTable) : Table := ⟨v.start, v.stop, v.vtable, v.slots⟩

private theorem word (h : s.readLE pos width = some n) : uint s pos width = .ok n := by
  simp [uint, require, h]

private theorem forward (h : UOffset s i pos) : target s i = .ok pos := by
  have := h.forward
  simp [target, word h.word, check, show 4 ≤ pos - i by omega, h.small,
    show i + (pos - i) = pos by omega, bind, Except.bind, pure, Except.pure]

private theorem word32 (wf : s.wf = true) (h : s.readLE pos 4 = some n) : n < 2^32 := by
  rw [KBytes.readLE_eq _ wf] at h
  split at h
  · cases h
    have bound := Base256.leVal_lt ((s.toList.drop pos).take 4)
    have len : ((s.toList.drop pos).take 4).length = 4 := by simp; omega
    rw [len] at bound
    exact bound
  · contradiction

private theorem layout (wf : s.wf = true) (h : TableAt s t) :
    table s t.start = .ok (view t) := by
  obtain ⟨v, hv, _, addr⟩ := h.soffset
  have bound := word32 wf hv
  have addr' : (if v < 2^31 then t.start - v else t.start + (2^32 - v)) = t.vtable := by
    change (t.vtable : Int) = t.start - (if v < 2^31 then (v : Int) else (v : Int) - 2^32) at addr
    split <;> simp_all only [ite_true, ite_false] <;> omega
  have bounds := h.objectBounds
  have stop : t.start + (t.stop - t.start) = t.stop := by omega
  simp [table, view, h.startAligned.1, h.startAligned.2, word hv, addr',
    h.vtableAligned.1, h.vtableAligned.2, word h.vtableSize, word h.objectSize,
    h.vtableInside, bounds.2, show 4 ≤ t.stop - t.start by omega, stop,
    h.disjoint, check, bind, Except.bind, pure, Except.pure]

private theorem shape (h : t.slots ≤ n) : tableShape (view t) n = .ok () := by
  simp [tableShape, view, h]

private theorem at_slot {p : Option Nat} (h : SlotAt s t i width p) :
    slot s (view t) i width = .ok p := by
  cases h with
  | absent entry =>
    rcases entry with ⟨past, _⟩ | ⟨inside, read⟩
    · simp [slot, view, past, pure, Except.pure]
    · simp [slot, view, Nat.not_le.mpr inside, word read, bind, Except.bind, pure, Except.pure]
  | @present e entry positive aligned fits =>
    rcases entry with ⟨_, rfl⟩ | ⟨inside, read⟩
    · omega
    · simp [slot, view, Nat.not_le.mpr inside, word read, show e ≠ 0 by omega,
        positive, aligned, fits, check, bind, Except.bind, pure, Except.pure]

private theorem stored (h : SlotAt s t i width (some pos)) (inside : t.stop ≤ s.len) :
    uint s pos width = .ok (s.read pos width) := by
  cases h with
  | present _ _ _ fits =>
    apply word
    simp [KBytes.readLE, fits.trans inside]

private theorem number (h : ScalarField s t i width n) (inside : t.stop ≤ s.len) :
    scalar s (view t) i width = .ok n := by
  cases h with
  | default e => rw [scalar, at_slot e]; rfl
  | stored e => rw [scalar, at_slot e]; exact stored e inside

private theorem link {p : Option Nat} (h : RefField s t i p) :
    reference s (view t) i = .ok p := by
  cases h with
  | absent e => rw [reference, at_slot e]; rfl
  | present e addr =>
    simp [reference, at_slot e, Option.mapM, forward addr, bind, Except.bind]

private theorem elements {stride align first count : Nat} (h : VectorAt s t i stride align first count) :
    vector s (view t) i stride align = .ok (first, count) := by
  obtain ⟨h, alignment⟩ := h
  cases h with
  | absent e => rw [vector, link e]; rfl
  | present e aligned size fits =>
    simp [vector, link e, word size, aligned, fits, alignment,
      check, bind, Except.bind, pure, Except.pure]

private theorem empty {stride align : Nat} {reason : Unsupported} (h : EmptyVector s t i stride) :
    emptyVector s (view t) i stride align reason = .ok () := by
  obtain ⟨first, v⟩ := h
  rw [emptyVector, elements (align := align) ⟨v, .inl rfl⟩]
  rfl

private theorem boolean {b : Bool} (h : ScalarField s t i 1 (if b then 1 else 0))
    (inside : t.stop ≤ s.len) : bool s (view t) i = .ok b := by
  simp only [Silmaril.Formats.Arrow.bool, number h inside]
  cases b <;> rfl

private theorem map_entries {α : Type} {R : Nat → α → Prop} {is : List Nat} {xs : List α}
    (h : List.Forall₂ R is xs) (f : Nat → Except Error α)
    (atIndex : ∀ i x, R i x → f i = .ok x) : is.mapM f = .ok xs := by
  induction h with
  | nil => rfl
  | cons head _ ih => rw [List.mapM_cons, atIndex _ _ head, ih]; rfl

private theorem message_at {tag length : Nat} (msg : MessageAt limits s tag length) (nonzero : tag ≠ 0) :
    messageParts limits s = .ok (tag, view msg.payload, length) := by
  have h := msg.header
  have inside := h.layout.objectBounds.2
  simp [messageParts, h.source, Nat.not_lt.mpr h.budget, forward h.root, layout h.source h.layout,
    shape h.shape, number h.version inside, number msg.typeTag inside, nonzero, link msg.typeRef,
    layout h.source msg.layout, number msg.bodyLength inside, Nat.not_le.mpr msg.signedLength,
    empty h.custom, require, check, bind, Except.bind, pure, Except.pure]

private theorem long (h : LongAt s pos n) : natural64 s pos = .ok n := by
  simp [natural64, word h.1, check, h.2, bind, Except.bind, pure, Except.pure]

private theorem text {value : Option String} (h : TextAt s t i value) :
    optionalString s (view t) i = .ok value := by
  cases h with
  | absent ref => rw [optionalString, link ref]; rfl
  | present value ref aligned size fits nul bytes =>
    simp [optionalString, link ref, Option.mapM, stringAt, stringSpan, word size, aligned, fits,
      word nul, bytes, String.fromUTF8?, value.isValidUTF8, check, bind, Except.bind, pure, Except.pure]

variable {f : Dictionary.Field} {foot : Dictionary.DeltaFileFooter}
  {first count cap size : Nat} {input : KBytes}

private theorem field_eq (wf : s.wf = true) (w : FieldAt s pos f) :
    Dictionary.dictionaryField s w.field.start = .ok f := by
  have inside := w.layout.objectBounds.2
  have enc := w.dictTable.objectBounds.2
  have id : Dictionary.signedId s (view w.encoding) = .ok f.id := by
    rw [Dictionary.signedId, number w.id enc, ← w.signedId]
    rfl
  simp [Dictionary.dictionaryField, Dictionary.dictionaryFieldWith, Dictionary.dictionaryFieldOf,
    layout wf w.layout, shape w.shape, string, text w.label, w.normalized,
    boolean w.nullable inside, number w.tag inside, link w.typeRef, require,
    layout wf w.typeTable, shape (Nat.le_of_eq w.typeShape), link w.dictRef,
    layout wf w.dictTable, shape w.dictShape, id,
    boolean w.ordered enc, number w.dense enc, empty w.children, empty w.custom,
    bind, Except.bind, pure, Except.pure, Except.map]
  cases w.indexType with
  | omitted h => rw [link h]
  | explicit k ref addr slots width sign =>
    have bound := addr.objectBounds.2
    simp [link ref, layout wf addr, checkSignedInteger, shape slots, number width bound,
      boolean (b := true) sign bound, check, bind, Except.bind, pure, Except.pure]

private theorem schema_eq (wf : s.wf = true) (addr : TableAt s t) (w : SchemaAt limits s t f) :
    Dictionary.dictionarySchema false limits s (view t) = .ok f := by
  obtain ⟨k, vec⟩ := w.features
  have features := elements (align := 8) ⟨vec, .inl rfl⟩
  simp [Dictionary.dictionarySchema, schemaFields, shape w.shape, number w.endian addr.objectBounds.2,
    elements w.fields, Nat.not_lt.mpr w.cap, empty w.custom, Dictionary.dictionaryFeatures,
    Dictionary.replacementFeature, features, forward w.field.link, field_eq wf w.field,
    bind, Except.bind, pure, Except.pure, Except.map]

public theorem leading_eq (w : Leading limits input size f) :
    Dictionary.readSchema limits (input.slice 16 size) = .ok f := by
  simp [Dictionary.readSchema, Dictionary.readSchemaFor, message_at w.message (by decide),
    schema_eq w.message.header.source w.message.layout w.schema, bind, Except.bind]

private theorem root_eq (w : CountAt limits s t first count) :
    fileFooterTable limits s = .ok (view t) := by
  simp [fileFooterTable, w.source, Nat.not_lt.mpr w.budget, forward w.root,
    layout w.source w.layout, shape w.shape, number w.version w.layout.objectBounds.2,
    bind, Except.bind, pure, Except.pure]

public theorem no_base (w : CountAt limits s t first 0) :
    Dictionary.readDeltaFileFooter limits cap s = .error (.unsupported .dictionary) := by
  simp [Dictionary.readDeltaFileFooter, root_eq w, elements w.vector, bind, Except.bind]
  rfl

public theorem delta_limit (w : CountAt limits s t first (count + 1)) (short : cap < count) :
    Dictionary.readDeltaFileFooter limits cap s = .error (.limit .batches) := by
  simp [Dictionary.readDeltaFileFooter, root_eq w, elements w.vector, short, bind, Except.bind]
  rfl

private theorem block_eq {b : FileBlock} (w : BlockAt s pos b) :
    readFileBlock s pos = .ok b := by
  simp [readFileBlock, long w.1, word w.2.1, w.2.2.1, long w.2.2.2, check,
    bind, Except.bind, pure, Except.pure]

private theorem negative (w : NegativeBlock s pos) :
    readFileBlock s pos = .error (.malformed .flatbuffer) := by
  obtain ⟨a, m, b, x, y, z, h⟩ := w
  by_cases ha : a < 2^63
  · by_cases hm : m < 2^31
    · have hb : ¬ b < 2^63 := by omega
      simp [readFileBlock, natural64, word x, word y, word z, check, ha, hm, hb, bind, Except.bind, pure, Except.pure]
    · simp [readFileBlock, natural64, word x, word y, check, ha, hm, bind, Except.bind, pure, Except.pure]
  · simp [readFileBlock, natural64, word x, check, ha, bind, Except.bind]

private theorem after_schema (w : FooterHead limits s f count) (bound : count ≤ cap) :
    Dictionary.readDeltaFileFooter limits cap s = (do
      let base ← readFileBlock s w.first
      let ds ← (List.range count).mapM fun j => readFileBlock s (w.first + 24 * (j + 1))
      return ⟨f, base, ds, ← fileRecordBlocks limits s (view w.root)⟩) := by
  simp [Dictionary.readDeltaFileFooter, root_eq w.count, elements w.count.vector,
    Nat.not_lt.mpr bound, empty w.custom, link w.schemaRef, require, layout w.count.source w.layout,
    schema_eq w.count.source w.layout w.schema, bind, Except.bind]

public theorem negative_base (w : FooterHead limits s f count) (bound : count ≤ cap)
    (bad : NegativeBlock s w.first) :
    Dictionary.readDeltaFileFooter limits cap s = .error (.malformed .flatbuffer) := by
  rw [after_schema w bound, negative bad]
  rfl

private theorem after_updates {base : FileBlock} {ds : List FileBlock}
    (w : FooterHead limits s f ds.length) (bound : ds.length ≤ cap)
    (bs : BlocksAt s w.first (base :: ds)) :
    Dictionary.readDeltaFileFooter limits cap s =
      (fileRecordBlocks limits s (view w.root)).map (Dictionary.DeltaFileFooter.mk f base ds) := by
  simp only [BlocksAt, List.length_cons, List.range_succ_eq_map, List.forall₂_cons,
    List.forall₂_map_left_iff, Nat.mul_zero, Nat.add_zero] at bs
  have rest := map_entries bs.2 (fun j => readFileBlock s (w.first + 24 * (j + 1)))
    (fun _ _ h => block_eq h)
  rw [after_schema w bound, block_eq bs.1, rest]
  cases fileRecordBlocks limits s (view w.root) <;> rfl

public theorem record_limit {base : FileBlock} {ds : List FileBlock}
    (w : FooterHead limits s f ds.length) (bound : ds.length ≤ cap)
    (bs : BlocksAt s w.first (base :: ds)) (vec : VectorAt s w.root 3 24 8 first count)
    (short : limits.batches < count) :
    Dictionary.readDeltaFileFooter limits cap s = .error (.limit .batches) := by
  rw [after_updates w bound bs]
  simp [fileRecordBlocks, elements vec, short, bind, Except.bind, Except.map]
  rfl

public theorem footer_eq (w : FooterAt limits s foot) (d : foot.deltas.length ≤ cap)
    (r : foot.records.length ≤ limits.batches) :
    Dictionary.readDeltaFileFooter limits cap s = .ok foot := by
  have records := map_entries w.records (fun i => readFileBlock s (w.first + 24 * i))
    (fun _ _ h => block_eq h)
  rw [after_updates w.head d w.dictionaries]
  simp [fileRecordBlocks, elements w.vector, Nat.not_lt.mpr r, records, bind, Except.bind, Except.map]

end Silmaril.Proofs.Formats.Feather.V2.Dictionary.Framing
