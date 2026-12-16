module

public import Silmaril.Formats.Feather.V2.Dictionary.Records.Defs
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Feather.V2.Dictionary.Updates.Thms
import all Silmaril.Formats.Arrow.Metadata.Defs
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Prelude.Sector.Digits.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Dictionary.Records

open Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1.FlatBuffers
open Silmaril.Formats.Feather.V1 (FBTable)
open Silmaril.Formats.Feather.V2.Temporal.Metadata (VectorAt EmptyVector MessageAt)
open Silmaril.Formats.Feather.V2.Dictionary.Records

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

private theorem message_at {tag length : Nat} (msg : MessageAt limits s tag length) (nonzero : tag ≠ 0) :
    messageParts limits s = .ok (tag, view msg.payload, length) := by
  have h := msg.header
  have inside := h.layout.objectBounds.2
  simp [messageParts, h.source, Nat.not_lt.mpr h.budget, forward h.root, layout h.source h.layout,
    shape h.shape, number h.version inside, number msg.typeTag inside, nonzero, link msg.typeRef,
    layout h.source msg.layout, number msg.bodyLength inside, Nat.not_le.mpr msg.signedLength,
    empty h.custom, require, check, bind, Except.bind, pure, Except.pure]

private theorem rows_error (w : RowWord limits s n) (bad : 2^63 ≤ n ∨ limits.rows < n) :
    Dictionary.readBatchMessage limits s =
      .error (if 2^63 ≤ n then .malformed .flatbuffer else .limit .rows) := by
  have vectors : batchVectors limits s (view w.message.payload) =
      .error (if 2^63 ≤ n then .malformed .flatbuffer else .limit .rows) := by
    by_cases high : 2^63 ≤ n
    · simp [batchVectors, shape w.shape, number w.word w.message.layout.objectBounds.2,
        check, high, Nat.not_lt.mpr high, bind, Except.bind]
    · have short := bad.resolve_left high
      simp [batchVectors, shape w.shape, number w.word w.message.layout.objectBounds.2,
        check, high, Nat.lt_of_not_ge high, short, bind, Except.bind]
      rfl
  simp [Dictionary.readBatchMessage, Dictionary.readBatchMessageFor, message_at w.message (by decide),
    batch, vectors, bind, Except.bind]

open Silmaril.Formats.Feather.V2.Dictionary.Updates (Entry)
open Silmaril.Formats.Arrow.Dictionary (BatchMessage)
open Silmaril.Formats.Arrow.Dictionary.File (OpenError)
open Silmaril.Formats.Arrow.Dictionary.File.Internal (checkBlock checkBlockWith checkBlockUsing checkRecords)

variable {lim : Dictionary.File.Limits} {input : KBytes} {f : Dictionary.Field}
  {rows next : Nat} {d : FileBlock} {ds : List FileBlock} {m : BatchMessage}
  {xs : List Entry} {r : Except OpenError (List Entry × Nat)}

public theorem block_eq {result : Except OpenError BatchMessage} (wf : input.wf = true)
    (w : BlockAt lim.ipc input i d result) :
    (checkBlock lim input (.record i) d).map (·.message) = result := by
  unfold checkBlock checkBlockWith checkBlockUsing
  cases w with
  | marker aligned room zero =>
    have env : readEnvelope lim.ipc input d.offset = .error (.malformed .continuation) := by
      simp [readEnvelope, readPrefix, aligned, Nat.not_lt.mpr room, zero]
    split <;> simp_all [Except.map]
    rfl
  | eos h =>
    have env := (readEnvelope_iff _ _ _ _ wf).mpr h
    split <;> simp_all [Except.map]
    rfl
  | extent h bad =>
    have env := (readEnvelope_iff _ _ _ _ wf).mpr h
    split <;> simp_all [Except.map]
    rfl
  | rows h fits word bad =>
    have env := (readEnvelope_iff _ _ _ _ wf).mpr h
    have md := rows_error word bad
    split <;> simp_all
    subst_vars
    split <;> simp_all [Except.map]
    rfl
  | @header size m h fits words =>
    have env := (readEnvelope_iff _ _ _ _ wf).mpr h
    have md := Silmaril.Formats.Feather.V2.Dictionary.Updates.metadata words
    split <;> simp_all
    subst_vars
    split <;> simp_all
    split <;> simp_all [Except.map] <;> rfl

private theorem checked (wf : input.wf = true) (w : BlockAt lim.ipc input i d (.ok m)) :
    ∃ b, checkBlock lim input (.record i) d = .ok b ∧ b.message = m := by
  have h := block_eq wf w
  cases hb : checkBlock lim input (.record i) d with
  | error => simp [hb, Except.map] at h
  | ok b => exact ⟨b, rfl, by simpa [hb, Except.map] using h⟩

public theorem charge_iff :
    charge f i rows d m = .ok next ↔
      m.kind = .record ∧ m.metadata.rowCount ≤ rows ∧ next = rows - m.metadata.rowCount := by
  unfold charge
  cases m.kind with
  | dictionary => simp
  | record => by_cases h : m.metadata.rowCount ≤ rows <;> simp [h, eq_comm]

public theorem records_eq (wf : input.wf = true) (w : Replay lim.ipc input f i rows ds r) :
    (checkRecords lim input f i rows ds).map (fun rs => rs.val.map entry) = r.map Prod.fst := by
  induction w with
  | done => rfl
  | @block i rows d ds e bad =>
    have h := block_eq wf bad
    cases hb : checkBlock lim input (.record i) d <;> simp_all [checkRecords, Except.map, bind, Except.bind]
  | @refused i rows d ds m e w bad =>
    obtain ⟨b, hb, eq⟩ := checked wf w
    subst m
    rw [checkRecords, hb]
    simp only [bind, Except.bind]
    split
    · rename_i id flag kind
      simp [charge, kind] at bad
      subst e
      simp only [Dictionary.Stream.Internal.dictionaryAfterLoad, ne_comm (a := f.id), ite_not]
      rfl
    · rename_i kind
      by_cases enough : b.message.metadata.rowCount ≤ rows
      · simp [charge, kind, enough] at bad
      · simp [charge, kind, enough] at bad
        subst e
        rw [dite_eq_right enough]
        rfl
  | @more i rows d ds m next r w paid _ ih =>
    obtain ⟨b, hb, eq⟩ := checked wf w
    subst m
    obtain ⟨role, enough, rest⟩ := charge_iff.mp paid
    subst next
    rw [checkRecords, hb]
    simp only [bind, Except.bind]
    split
    · simp_all
    · rw [dite_eq_left enough]
      cases h : checkRecords lim input f (i + 1) (rows - b.message.metadata.rowCount) ds <;>
        cases r <;> simp_all [Except.map, pure, Except.pure, entry]

public theorem refused {e : OpenError} (wf : input.wf = true) (w : Replay lim.ipc input f i rows ds (.error e)) :
    checkRecords lim input f i rows ds = .error e := by
  have h := records_eq wf w
  cases hr : checkRecords lim input f i rows ds <;> simp_all [Except.map]

public theorem accepted (wf : input.wf = true) (w : Replay lim.ipc input f i rows ds (.ok (xs, next))) :
    ∃ rs, checkRecords lim input f i rows ds = .ok rs ∧ rs.val.map entry = xs := by
  have h := records_eq wf w
  cases hr : checkRecords lim input f i rows ds with
  | error => simp [hr, Except.map] at h
  | ok rs => exact ⟨rs, rfl, by simpa [hr, Except.map] using h⟩

public theorem charges {ipc : Limits} (w : Replay ipc input f i rows ds (.ok (xs, next))) :
    xs.map Prod.fst = ds ∧ (cuts xs).sum + next = rows := by
  generalize ok : Except.ok (xs, next) = result at w
  induction w generalizing xs next with
  | done => cases ok; simp [cuts]
  | block | refused => cases ok
  | @more i rows d ds m left r _ paid _ ih =>
    cases r with
    | error => cases ok
    | ok pair =>
      obtain ⟨ys, rem⟩ := pair
      cases ok
      obtain ⟨order, total⟩ := ih rfl
      obtain ⟨_, enough, rest⟩ := charge_iff.mp paid
      simp only [cuts, List.map_cons, List.sum_cons, order] at *
      exact ⟨True.intro, by omega⟩

public theorem entry_injective (u v : Dictionary.File.RecordBlock lim input) (same : entry u = entry v) :
    u = v := by
  rcases u with ⟨a, ⟨x, _, _, _⟩, _⟩
  rcases v with ⟨b, ⟨y, _, _, _⟩, _⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  rfl

public theorem ordered_iff {ipc : Limits} (complete : ∀ e ∈ xs, RecordAt ipc input e) :
    Replay ipc input f i rows (xs.map Prod.fst) (.ok (xs, next)) ↔
      (cuts xs).sum + next = rows := by
  refine ⟨fun h => (charges h).2, ?_⟩
  intro total
  induction xs generalizing i rows with
  | nil =>
    simp [cuts] at total
    subst rows
    exact .done
  | cons e xs ih =>
    obtain ⟨d, m⟩ := e
    obtain ⟨size, env, extent, words, body, kind⟩ := complete (d, m) (by simp)
    have block : BlockAt ipc input i d (.ok m) := by
      have h := BlockAt.header (i := i) (d := d) (m := m) env extent words
      rw [ite_eq_left body] at h
      exact h
    change (m.metadata.rowCount + (cuts xs).sum) + next = rows at total
    have paid := (charge_iff (f := f) (i := i) (rows := rows) (d := d) (m := m)).mpr
      ⟨kind, by omega, rfl⟩
    have tail := ih (i := i + 1) (rows := rows - m.metadata.rowCount)
      (fun e mem => complete e (.tail _ mem)) (by omega)
    exact Replay.more block paid tail

end Silmaril.Proofs.Formats.Feather.V2.Dictionary.Records
