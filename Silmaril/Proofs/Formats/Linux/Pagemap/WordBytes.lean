module

public import Silmaril.Formats.Linux.Pagemap.WordBytesDefs
import Silmaril.Formats.Linux.Pagemap.Index
import Silmaril.Prelude.Bytes.Thms
import Init.Data.Array.OfFn
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Linux.Pagemap

open Silmaril.Formats.Linux.Pagemap WordBytes

universe u
variable {α : Type u}

theorem check_eq_ok_iff (window : WordWindow) (source : KBytes) :
    window.check source = .ok () ↔ window.Valid source := by
  unfold WordWindow.check WordWindow.checkExtent WordWindow.Valid
  split <;> simp_all
  split <;> simp_all

theorem word_fits {window : WordWindow} {source : KBytes} (valid : window.Valid source)
    {ordinal : Nat} (within : ordinal < window.count) :
    window.byteOffset ordinal + 8 ≤ source.len := by
  obtain ⟨_, _, lower, upper⟩ := valid
  change window.sourceBase ≤ window.span.start at lower
  simp only [Span.stop] at upper
  unfold WordWindow.byteOffset WordWindow.count at *
  omega

theorem keyRange (window : WordWindow) {source : KBytes} (valid : window.Valid source) (key : Nat) :
    (window.first ≤ key ∧ key - window.first < window.count) ↔
      window.span.start ≤ 8 * key ∧ 8 * key + 8 ≤ window.span.stop := by
  have ⟨offset, length, _⟩ := valid
  unfold WordWindow.first WordWindow.count Span.stop
  omega

theorem byteOffset_of_key {window : WordWindow} {source : KBytes} (valid : window.Valid source)
    {key : Nat} (lower : window.first ≤ key) :
    window.byteOffset (key - window.first) = 8 * key - window.sourceBase := by
  obtain ⟨aligned, _, inBuffer, _⟩ := valid
  change window.sourceBase ≤ window.span.start at inBuffer
  unfold WordWindow.first at lower
  unfold WordWindow.byteOffset WordWindow.first
  omega

private theorem reversePacked_spec (width value : Nat) :
    reversePacked width value = KBytes.leVal (KBytes.unpack width value).reverse := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih =>
    simp [reversePacked, KBytes.unpack, List.reverse_cons, KBytes.leVal_append, KBytes.length_unpack,
      KBytes.leVal, UInt8.toNat_ofNat', ih]

theorem readWord_eq_spec (order : ByteOrder) (source : KBytes) (offset : Nat)
    (wf : source.wf = true) (fits : offset + 8 ≤ source.len) :
    readWord order source offset = wordSpec order ((source.toList.drop offset).take 8) := by
  cases order
  · simp [readWord, wordSpec, KBytes.read_eq source offset 8 wf fits]
  · simp [readWord, wordSpec, reversePacked_spec, KBytes.unpack_read source wf fits]

theorem parseList_eq_spec (order : ByteOrder) (decode : UInt64 → α) (source : KBytes)
    (window : WordWindow) (wf : source.wf = true) :
    parseList order decode source window = (window.check source).map
      (fun _ => listSpec order decode source.toList window) := by
  cases checked : window.check source with
  | error e => simp [parseList, parseArray, checked, Except.map]
  | ok checkedUnit =>
    have valid := (check_eq_ok_iff window source).mp (by simpa using checked)
    simp only [parseList, parseArray, checked, Except.map, ArrayTable.toList, listSpec,
      Array.toList_ofFn]
    congr 2
    apply congrArg List.ofFn
    funext ordinal
    rw [readWord_eq_spec order source _ wf (word_fits valid ordinal.isLt)]

theorem parseArray_eq_spec (order : ByteOrder) (decode : UInt64 → α) (source : KBytes)
    (window : WordWindow) (wf : source.wf = true) :
    parseArray order decode source window = (window.check source).map
      (fun _ => ArrayTable.ofList (listSpec order decode source.toList window)) := by
  have result := congrArg (Except.map ArrayTable.ofList) (parseList_eq_spec order decode source window wf)
  cases checked : window.check source with
  | error e => simp [parseArray, checked, Except.map]
  | ok checkedUnit =>
    simp only [parseList, parseArray, checked, Except.map, ArrayTable.ofList_toList] at result ⊢
    exact result

theorem lookup_eq_parseArray (order : ByteOrder) (decode : UInt64 → α) (source : KBytes)
    (window : WordWindow) (key : Nat) :
    lookup order decode source window key =
      (parseArray order decode source window).map (·.lookup key) := by
  cases checked : window.check source with
  | error e => simp [lookup, parseArray, checked, Except.map]
  | ok checkedUnit =>
    by_cases h : window.first ≤ key <;>
      simp [lookup, parseArray, checked, Except.map, ArrayTable.lookup,
        Array.getElem?_ofFn, h]

theorem lookup_eq_spec (order : ByteOrder) (decode : UInt64 → α) (source : KBytes)
    (window : WordWindow) (key : Nat) (wf : source.wf = true) :
    lookup order decode source window key = (window.check source).map
      (fun _ => (listSpec order decode source.toList window).lookup key) := by
  rw [lookup_eq_parseArray, parseArray_eq_spec order decode source window wf]
  cases window.check source <;> simp [Except.map]

theorem lookup_eq_parseTree (order : ByteOrder) (decode : UInt64 → α) (source : KBytes)
    (window : WordWindow) (key : Nat) :
    lookup order decode source window key = (parseTree order decode source window).map (·.lookup key) := by
  rw [lookup_eq_parseArray]
  unfold parseTree
  cases parseArray order decode source window <;> simp [Except.map]

theorem lookup_eq_window (order : ByteOrder) (decode : UInt64 → α) (source : KBytes)
    (window : WordWindow) (key : Nat) (valid : window.Valid source) :
    lookup order decode source window key = .ok
      (if window.span.start ≤ 8 * key ∧ 8 * key + 8 ≤ window.span.stop then
        some (decode (readWord order source (8 * key - window.sourceBase))) else none) := by
  unfold lookup
  simp only [(check_eq_ok_iff window source).mpr valid, Except.map]
  by_cases inside : window.first ≤ key ∧ key - window.first < window.count
  · rw [ite_eq_left inside, ite_eq_left ((keyRange window valid key).mp inside),
      byteOffset_of_key valid inside.1]
  · rw [ite_eq_right inside, ite_eq_right (fun h => inside ((keyRange window valid key).mpr h))]

end Silmaril.Proofs.Formats.Linux.Pagemap
