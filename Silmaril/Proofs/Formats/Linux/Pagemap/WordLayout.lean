module

public import Silmaril.Formats.Linux.Pagemap.WordLayout.Defs
import Silmaril.Prelude.Bytes.Thms
import Silmaril.Prelude.SparseTree.Thms
import Init.Data.List.Monadic
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.Range
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Linux.Pagemap.WordLayout

open Silmaril.Formats.Linux.Pagemap
open Silmaril.Prelude

universe u
variable {α : Type u}

private theorem gather_eq_slice (readByte : Nat → Option UInt8) (bytes : List UInt8)
    (agrees : ∀ i < bytes.length, readByte i = bytes[i]?) (offset width : Nat)
    (fits : offset + width ≤ bytes.length) :
    ((List.range' offset width).mapM readByte) = some ((bytes.drop offset).take width) := by
  induction width generalizing offset with
  | zero => rfl
  | succ width ih =>
    have inside : offset < bytes.length := by omega
    rw [List.range'_succ, List.mapM_cons, agrees offset inside, List.getElem?_eq_getElem inside,
      ih (offset + 1) (by omega), List.drop_eq_getElem_cons inside, List.take_succ_cons]
    rfl

theorem groupWord_eq_readWord (order : ByteOrder) (readByte : Nat → Option UInt8)
    (source : KBytes) (wf : source.wf = true)
    (agrees : ∀ i < source.len, readByte i = source.toList[i]?) (offset : Nat)
    (fits : offset + 8 ≤ source.len) :
    WordLayout.groupWord order readByte offset = some (WordBytes.readWord order source offset) := by
  have length := KBytes.length_toList source wf
  rw [WordLayout.groupWord, gather_eq_slice readByte source.toList
    (by simpa only [length] using agrees) offset 8 (by simpa only [length] using fits),
    WordBytes.readWord_eq_spec order source offset wf fits]
  rfl

private theorem group_get (order : ByteOrder) (readByte : Nat → Option UInt8)
    (window : WordWindow) (ordinal : Nat) (inside : ordinal < window.count) :
    (SparseTree.ofFn
      (fun i => if i < window.count then WordLayout.groupWord order readByte (window.byteOffset i)
        else none)
      (minHeight window.count) 0).getLeaf ordinal =
      WordLayout.groupWord order readByte (window.byteOffset ordinal) := by
  rw [SparseTree.ofFn_getLeaf _ _ _ _ (Nat.lt_of_lt_of_le inside (minHeight_bound _))]
  simp [inside]

theorem group_lookup (order : ByteOrder) (length : Nat) (readByte : Nat → Option UInt8)
    (window : WordWindow) (decode : UInt64 → α) (key : Nat) :
    (WordLayout.group order length readByte window).map (fun layout => layout.lookup decode key) =
      (window.checkExtent length).map (fun _ =>
        if window.first ≤ key ∧ key - window.first < window.count then
          match WordLayout.groupWord order readByte (window.byteOffset (key - window.first)) with
          | some word => .occupied (decode word)
          | none => .vacant
        else .pastEnd) := by
  cases checked : window.checkExtent length with
  | error reason => simp [WordLayout.group, checked, Except.map]
  | ok validated =>
    simp only [WordLayout.group, checked, Except.map, WordLayout.lookup, Layout.lookup]
    by_cases lower : window.first ≤ key
    · by_cases inside : key - window.first < window.count
      · simp only [Nat.not_lt.mpr lower, ite_false, lower, inside, and_self, ite_true]
        rw [group_get _ _ _ _ inside]
        cases WordLayout.groupWord order readByte (window.byteOffset (key - window.first)) <;> rfl
      · simp [Nat.not_lt.mpr lower, lower, inside]
    · simp [Nat.lt_of_not_ge lower, lower]

theorem group_records_eq_parseList (order : ByteOrder) (decode : UInt64 → α)
    (readByte : Nat → Option UInt8) (source : KBytes) (window : WordWindow)
    (wf : source.wf = true) (agrees : ∀ i < source.len, readByte i = source.toList[i]?) :
    (WordLayout.group order source.len readByte window).map (·.records decode) =
      (WordBytes.parseList order decode source window).map
        (fun table => ⟨table.first, table.records.map some⟩) := by
  have check : window.checkExtent source.len = window.check source := rfl
  cases checked : window.check source with
  | error reason =>
    simp [WordLayout.group, check, WordBytes.parseList, WordBytes.parseArray, checked, Except.map]
  | ok validated =>
    have valid := (window.check_eq_ok_iff source).mp (by simpa using checked)
    simp only [WordLayout.group, check, checked, WordLayout.records, Layout.toOptionList, Except.map,
      WordBytes.parseList, WordBytes.parseArray, ArrayTable.toList, Array.toList_ofFn]
    congr 2
    apply List.ext_getElem (by simp)
    intro ordinal hl hr
    have inside : ordinal < window.count := by simpa using hl
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [group_get _ _ _ _ inside,
      groupWord_eq_readWord order readByte source wf agrees _ (WordWindow.word_fits valid inside)]
    rfl

theorem group_lookup_eq_lookup (order : ByteOrder) (decode : UInt64 → α)
    (readByte : Nat → Option UInt8) (source : KBytes) (window : WordWindow) (key : Nat)
    (wf : source.wf = true) (agrees : ∀ i < source.len, readByte i = source.toList[i]?) :
    (WordLayout.group order source.len readByte window).map (fun layout => layout.lookup? decode key) =
      WordBytes.lookup order decode source window key := by
  let project : Cell α → Option α
    | .occupied record => some record
    | _ => none
  have check : window.checkExtent source.len = window.check source := rfl
  have lookup := congrArg (Except.map project)
    (group_lookup order source.len readByte window decode key)
  cases checked : window.check source with
  | error reason =>
    simp [WordLayout.group, check, WordBytes.lookup, checked, Except.map]
  | ok validated =>
    have valid := (window.check_eq_ok_iff source).mp (by simpa using checked)
    have projected : (WordLayout.group order source.len readByte window).map
        (fun layout => layout.lookup? decode key) =
        ((WordLayout.group order source.len readByte window).map
          (fun layout => layout.lookup decode key)).map project := by
      cases WordLayout.group order source.len readByte window <;> rfl
    rw [projected, lookup]
    simp only [check, checked, Except.map, WordBytes.lookup]
    split
    next inside =>
      rw [groupWord_eq_readWord order readByte source wf agrees _
        (WordWindow.word_fits valid inside.2)]
    next => rfl

theorem ofCapture_records_eq_parseList (file : ProcFile) (order : ByteOrder) (capture : WordCapture)
    (wf : capture.bytes.wf = true) :
    (WordLayout.ofCapture order capture).map file.wordRecords =
      (file.parseList order capture).map (fun table => ⟨table.first, table.records.map some⟩) :=
  group_records_eq_parseList order file.decode capture.bytes.get? capture.bytes capture.window
    wf (fun i _ => KBytes.get?_eq capture.bytes wf i)

theorem ofCapture_lookup_eq_lookup (file : ProcFile) (order : ByteOrder) (capture : WordCapture)
    (key : file.Key) (wf : capture.bytes.wf = true) :
    (WordLayout.ofCapture order capture).map (fun layout => file.lookupWords? layout key) =
      file.lookup order capture key :=
  group_lookup_eq_lookup order file.decode capture.bytes.get? capture.bytes capture.window
    (file.keyNumber key) wf (fun i _ => KBytes.get?_eq capture.bytes wf i)

end Silmaril.Proofs.Formats.Linux.Pagemap.WordLayout
