module

public import Silmaril.Formats.Feather.V2.Dictionary.Expansion.Defs
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.Layout.Thms
import Silmaril.Formats.Arrow.Dictionary.File.Thms
import Silmaril.Prelude.Bytes.Thms

namespace Silmaril.Proofs.Formats.Feather.V2.Dictionary.Expansion

open Silmaril.Formats
open Arrow (Buffer FieldNode Value)
open Arrow.Dictionary (Field BatchMessage)
open Arrow.Dictionary.Stream (Error Indices int32?)
open Arrow.Dictionary.Stream.Internal (indexField readColumn)
open Silmaril.Formats.Feather.V2.Dictionary.Expansion

variable {bitmap data : KBytes} {i : Nat} {xs : Indices}

public theorem slot_iff (bits : bitmap.wf = true) (words : data.wf = true) (x : Option Int32) :
    Arrow.Body.CellWire (.int32 bitmap data) i (x.map Value.int32) ↔ Slot bitmap data i x := by
  constructor
  · rintro ⟨live, bit, word, read, eq⟩
    rw [KBytes.readLE_eq data words, KBytes.length_toList data words] at read
    split at read
    · rename_i bound
      cases Option.some.inj read
      have valid := (Arrow.Body.validAt_iff bitmap bits i live).mp bit
      cases live <;> cases x <;> simp at eq
      · exact ⟨valid, bound, by simp⟩
      · exact ⟨valid, bound, by simpa using eq⟩
    · contradiction
  · rintro ⟨bit, bound, val⟩
    refine ⟨x.isSome, (Arrow.Body.validAt_iff bitmap bits i _).mpr bit,
      KBytes.leVal ((data.toList.drop (4 * i)).take 4), ?_, ?_⟩
    · rw [KBytes.readLE_eq data words, KBytes.length_toList data words, ite_eq_left bound]
    · cases x with
      | none => rfl
      | some v => simp [val v rfl]

private theorem cells_iff (bits : bitmap.wf = true) (words : data.wf = true) (is : List Nat) :
    Arrow.Body.CellsWire (.int32 bitmap data) is (tagged xs) ↔
      List.Forall₂ (Slot bitmap data) is xs := by
  induction is generalizing xs with
  | nil => cases xs <;> simp [Arrow.Body.CellsWire, tagged]
  | cons i is ih =>
    cases xs with
    | nil => simp [Arrow.Body.CellsWire, tagged]
    | cons x xs =>
      change (Arrow.Body.CellWire _ i (x.map Value.int32) ∧ Arrow.Body.CellsWire _ is (tagged xs)) ↔ _
      rw [slot_iff bits words, ih]
      simp

private theorem nulls (xs : Indices) :
    (tagged xs).countP Option.isNone = xs.countP Option.isNone := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all [tagged]

public theorem column_iff (bits : bitmap.wf = true) (words : data.wf = true) (node : FieldNode) :
    Arrow.Body.readColumn node (.int32 bitmap data) = .ok (tagged xs) ↔
      Cells node bitmap data xs ∧ xs.countP Option.isNone = node.nullCount := by
  rw [Arrow.Body.readColumn_iff]
  simp only [Arrow.Body.ColumnWire, Arrow.Body.ColumnBuffers.validity, Arrow.Body.PayloadExtent,
    cells_iff bits words, nulls]
  exact ⟨fun ⟨v, s, h, c⟩ => ⟨⟨v, s, h⟩, c⟩, fun ⟨h, c⟩ => ⟨h.validity, h.storage, h.slots, c⟩⟩

private theorem read_cells (bits : bitmap.wf = true) (words : data.wf = true) {is : List Nat}
    (h : List.Forall₂ (Slot bitmap data) is xs) :
    is.mapM (Arrow.Body.readCell (.int32 bitmap data)) = .ok (tagged xs) := by
  induction h with
  | nil => rfl
  | cons slot _ ih =>
    have one := (Arrow.Body.readCell_iff _ _ _).mpr ((slot_iff bits words _).mpr slot)
    rw [List.mapM_cons, one, ih]
    rfl

variable {lim : Arrow.Dictionary.File.Limits} {input : KBytes} {start : Nat} {f : Field} {m : BatchMessage}

public theorem window_exact (wf : input.wf = true) (extent : start + m.bodyLength ≤ input.len)
    (l : Layout f m) {b : Buffer} (h : b ∈ m.metadata.buffers) :
    (window input start m b).wf = true ∧ (window input start m b).len = b.length ∧
      (window input start m b).toList = (input.toList.drop (start + b.offset)).take b.length := by
  have body := KBytes.wf_slice input start m.bodyLength wf extent
  have len := KBytes.len_slice input start m.bodyLength
  have bound := (Arrow.BuffersFit.mem_fits l.fits.2.2.2 h).2.2
  have bytes := KBytes.toList_slice input start m.bodyLength wf extent
  rw [← len] at bound
  refine ⟨KBytes.wf_slice _ _ _ body bound, KBytes.len_slice _ _ _, ?_⟩
  exact Arrow.Dictionary.File.Internal.buffer_bytes body (by rw [len]; exact bytes) bound

public theorem word_exact (wf : input.wf = true) (extent : start + m.bodyLength ≤ input.len)
    (l : Layout f m) (cells : Cells l.node (window input start m l.bitmap) (window input start m l.data) xs)
    (j : Fin xs.length) :
    let word := KBytes.leVal ((input.toList.drop (start + l.data.offset + 4 * j.val)).take 4)
    (window input start m l.data).readLE (4 * j.val) 4 = some word ∧
      ∃ live, Feather.V2.Dictionary.Payload.Bit (window input start m l.bitmap) j.val live ∧
        xs[j.val] = if live then some (Int32.ofNat word) else none := by
  have slot := cells.slots.get (by rw [cells.slots.length_eq]; exact j.isLt) j.isLt
  simp only [List.get_eq_getElem, List.getElem_range] at slot
  obtain ⟨bit, bound, val⟩ := slot
  obtain ⟨good, len, bytes⟩ := window_exact wf extent l (b := l.data) (by simp [l.buffers])
  have read := KBytes.readLE_eq _ good (4 * j.val) 4
  rw [KBytes.length_toList _ good, ite_eq_left bound] at read
  have original := Arrow.Dictionary.File.Internal.window_word good (by rw [len]; exact bytes) read
  rw [original] at read val
  refine ⟨read, _, bit, ?_⟩
  cases h : xs[j.val] with
  | none => rfl
  | some v => simp [val v h]

private theorem projected (xs : Indices) : (tagged xs).map int32? = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp_all [tagged, int32?]

public theorem column_eq {r : Except Error Indices} (wf : input.wf = true)
    (aligned : start % 8 = 0) (padded : m.bodyLength % 8 = 0) (extent : start + m.bodyLength ≤ input.len)
    (h : ColumnAt lim.ipc input start f m r) :
    (readColumn lim input start m (indexField f)).map (List.map int32?) = r := by
  let body := input.slice start m.bodyLength
  have len : body.len = m.bodyLength := KBytes.len_slice _ _ _
  have read (cap : m.bodyLength ≤ lim.ipc.bodyBytes) :=
    (Arrow.readBody_iff lim.ipc input start m.bodyLength body).mpr ⟨aligned, padded, cap, extent, rfl⟩
  have decode (cap : m.bodyLength ≤ lim.ipc.bodyBytes) (l : Layout f m) :
      readColumn lim input start m (indexField f) =
        (Arrow.Body.readColumn l.node (.int32 (window input start m l.bitmap)
          (window input start m l.data))).mapError Error.column := by
    have fits : m.metadata.Fits [indexField f] body.len := len.symm ▸ l.fits
    obtain ⟨frame, check⟩ := (Arrow.validateBatch_iff _ _ _).mpr fits
    have eq : frame = ⟨m.metadata, body, fits⟩ := by
      simpa [Arrow.validateBatch, fits] using check.symm
    simp only [readColumn, read cap, check, eq, Except.mapError, bind, Except.bind, l.nodes, l.buffers]
    rfl
  have bits (l : Layout f m) := (window_exact wf extent l (b := l.bitmap) (by simp [l.buffers])).1
  have words (l : Layout f m) := window_exact wf extent l (b := l.data) (by simp [l.buffers])
  cases h with
  | cap large =>
    simp [readColumn, Arrow.readBody, aligned, padded, large, Except.mapError, Except.map, bind, Except.bind]
  | layout cap bad =>
    simp [readColumn, read cap, Arrow.validateBatch, len, bad, Except.mapError, Except.map, bind, Except.bind]
  | bitmap cap l short =>
    rw [decode cap l]
    simp [Arrow.Body.readColumn, Arrow.Body.ColumnBuffers.validity, short]
    rfl
  | words cap l ok short =>
    have small : ¬ 4 * l.node.length ≤ (window input start m l.data).len := by
      rw [(words l).2.1]; omega
    rw [decode cap l]
    simp [Arrow.Body.readColumn, Arrow.Body.ColumnBuffers.validity, Arrow.Body.PayloadExtent,
      ok, small, Arrow.Body.ColumnBuffers.payloadError]
    rfl
  | count cap l cells bad =>
    rw [decode cap l]
    have all := read_cells (bits l) (words l).1 cells.slots
    simp [Arrow.Body.readColumn, Arrow.Body.ColumnBuffers.validity, Arrow.Body.PayloadExtent,
      cells.validity, cells.storage, all, nulls, bad, bind, Except.bind]
    rfl
  | valid cap l cells count =>
    rw [decode cap l, (column_iff (bits l) (words l).1 _).mpr ⟨cells, count⟩]
    simp [Except.mapError, Except.map, projected]

end Silmaril.Proofs.Formats.Feather.V2.Dictionary.Expansion
