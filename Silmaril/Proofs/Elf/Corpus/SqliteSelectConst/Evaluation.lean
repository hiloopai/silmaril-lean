module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Execution.Defs

@[expose] public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst

open Silmaril.Elf.Corpus.SqliteSelectConst
open Silmaril.Process Silmaril.Process.Mt

theorem get_install (m : ByteMemory) (base : Nat) (bs : List Byte) (address : Nat) :
    (Memory.install m base bs).get? address =
      if base ≤ address ∧ address < base + bs.length then bs[address - base]? else m.get? address := by
  split
  · rename_i h
    have index : address - base < bs.length := by omega
    have eq : base + (address - base) = address := by omega
    rw [List.getElem?_eq_getElem index]
    simpa only [eq] using Memory.install_get m base bs (address - base) index
  · rename_i h
    exact Memory.install_outside m base bs address (by omega)

/-- The byte of a packed span, with lookup independent of the hash table's
implementation and the Lean host's machine-word width. -/
def spanByte (span : Image.Span) (address : Nat) : Option Byte :=
  if span.address ≤ address ∧ address < span.address + span.width then
    some (BitVec.ofNat 8 (span.contents >>> (8 * (address - span.address))))
  else none

theorem span_get (m : ByteMemory) (s : Image.Span) (address : Nat) :
    (Memory.install m s.address s.bytes).get? address =
      (spanByte s address).orElse (fun _ => m.get? address) := by
  rw [get_install]
  simp only [Image.Span.bytes, Silmaril.Elf.Link.ElfBind.leBytes, List.length_map, List.length_range]
  unfold spanByte
  split
  · rename_i within
    rw [List.getElem?_map, List.getElem?_range (by omega)]
    rfl
  · rfl

def readSpans (spans : List Image.Span) (address : Nat) : Option Byte :=
  spans.findSome? (fun span => spanByte span address)

theorem get_spans (m : ByteMemory) (spans : List Image.Span) (address : Nat) :
    (install m spans).get? address = (readSpans spans.reverse address).orElse (fun _ => m.get? address) := by
  induction spans generalizing m with
  | nil => rfl
  | cons s rest ih =>
    rw [show install m (s :: rest) = install (Memory.install m s.address s.bytes) rest from rfl,
      ih, span_get]
    simp only [readSpans, List.reverse_cons, List.findSome?_append, List.findSome?_cons,
      List.findSome?_nil]
    cases List.findSome? (fun span => spanByte span address) rest.reverse <;>
      cases spanByte s address <;> rfl

theorem get_empty (capacity address : Nat) :
    (Std.ExtHashMap.emptyWithCapacity capacity : ByteMemory).get? address = none := by simp

private theorem slice_installed (m : ByteMemory) (base : Nat) (bs : List Byte) (offset width : Nat)
    (fits : offset + width ≤ bs.length) :
    Memory.readBacking (Memory.install m base bs) (base + offset) width =
      some ((bs.drop offset).take width) := by
  induction width generalizing offset with
  | zero => rfl
  | succ width ih =>
    have member : offset < bs.length := by omega
    have nextFits : offset + 1 + width ≤ bs.length := by omega
    rw [Memory.readBacking, Memory.install_get _ _ _ _ member,
      show base + offset + 1 = base + (offset + 1) by omega, ih _ nextFits,
      List.drop_eq_getElem_cons member]
    rfl

def readCells (m : ByteMemory) (address : Nat) : Nat → Option (List Byte)
  | 0 => some []
  | n + 1 => do
    let byte ← m.get? address
    return byte :: (← readCells m (address + 1) n)

private theorem readCells_eq (m : ByteMemory) (address width : Nat) :
    readCells m address width = Memory.readBacking m address width := by
  induction width generalizing address with
  | zero => rfl
  | succ n ih => simp only [readCells, Memory.readBacking, ih]

theorem read_install (m : ByteMemory) (base : Nat) (bs : List Byte) (address width : Nat) :
    Memory.readBacking (Memory.install m base bs) address width =
      if base ≤ address ∧ address + width ≤ base + bs.length then
        some ((bs.drop (address - base)).take width)
      else if address + width ≤ base ∨ base + bs.length ≤ address then
        Memory.readBacking m address width
      else readCells (Memory.install m base bs) address width := by
  split
  · rename_i inside
    have eq : base + (address - base) = address := by omega
    simpa only [eq] using slice_installed m base bs (address - base) width (by omega)
  · split
    · rename_i apart
      apply Memory.readBacking_congr
      intro i hi
      exact Memory.install_outside m base bs (address + i) (by omega)
    · exact (readCells_eq _ _ _).symm

open Silmaril.X86 (Word)

theorem mt_le_eq (n : Nat) (word : Word) : le n word = Silmaril.X86.Ext.leBytes word n := by
  apply List.ext_getElem
  · simp [le]
  · intro i h₁ _
    simp [le, Silmaril.X86.Ext.leBytes, Silmaril.Machine.LittleEndian.wordByte]

theorem mt_decLE_eq (bs : List Byte) : decLE bs = Silmaril.X86.Ext.leValue bs := by
  induction bs <;> simp_all [decLE, Silmaril.X86.Ext.leValue]

theorem take_mt_le (n width : Nat) (word : Word) :
    (le n word).take width = le (min width n) word := by simp [le, ← List.map_take]

theorem take_leBytes (word : Word) (n width : Nat) :
    (Silmaril.X86.Ext.leBytes word n).take width =
      Silmaril.X86.Ext.leBytes word (min width n) := by
  simp only [← mt_le_eq, take_mt_le]

theorem decode_le (n : Nat) (word : Word) :
    decLE (le n word) = word.toNat % 2 ^ (8 * n) := by
  rw [mt_decLE_eq, mt_le_eq, Silmaril.X86.Ext.leValue_leBytes]

theorem frame_install (call : Call) (bytes : ByteMemory) (base : Nat) (data : List Byte) :
    (Memory.install bytes base data).filter (fun address _ => call.outside address) =
      if ((List.range data.length).all fun i => !call.outside (base + i)) then
        bytes.filter (fun address _ => call.outside address)
      else (Memory.install bytes base data).filter (fun address _ => call.outside address) := by
  split
  · rename_i removed
    apply Std.ExtHashMap.ext_getElem?
    intro address
    simp only [Std.ExtHashMap.getElem?_filter']
    cases keep : call.outside address with
    | false => cases (Memory.install bytes base data)[address]? <;> cases bytes[address]? <;> rfl
    | true =>
      have outside : address < base ∨ base + data.length ≤ address := by
        by_contra! within
        obtain ⟨lo, hi⟩ := within
        have bound : address - base < data.length := by omega
        have absent := List.all_eq_true.mp removed (address - base) (List.mem_range.mpr bound)
        rw [show base + (address - base) = address by omega, keep] at absent
        cases absent
      change ((Memory.install bytes base data).get? address).filter _ = (bytes.get? address).filter _
      rw [Memory.install_outside bytes base data address outside]
  · rfl

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst
