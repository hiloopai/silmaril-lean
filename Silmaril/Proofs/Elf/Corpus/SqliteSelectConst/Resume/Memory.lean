module

public import Silmaril.Elf.Corpus.SqliteSelectConst.Resume.Defs
public import Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Evaluation

@[expose] public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume

open Silmaril.Elf.Corpus.SqliteSelectConst Silmaril.Elf.Corpus.SqliteSelectConst.Resume
open Silmaril.Process

/-- Re-installing known fields leaves even the unobserved bytes untouched. -/
def restore (bytes : ByteMemory) : List Field → ByteMemory
  | [] => bytes
  | (base, data) :: rest => Memory.install (restore bytes rest) base data

theorem restore_eq {bytes : ByteMemory} {fs : List Field} (h : hasFields bytes fs) :
    restore bytes fs = bytes := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    obtain ⟨base, data⟩ := f
    obtain ⟨read, tail⟩ := List.cons.inj h
    rw [restore, ih tail]
    apply Std.ExtHashMap.ext_getElem?
    intro i
    change (Memory.install bytes base data).get? i = bytes.get? i
    by_cases inside : base ≤ i ∧ i < base + data.length
    · have bound : i - base < data.length := by omega
      have eq := (Memory.install_get bytes base data _ bound).trans
        (Memory.readBacking_get read _ bound).symm
      simpa only [show base + (i - base) = i by omega] using eq
    · exact Memory.install_outside bytes base data i (by omega)

/-- An opaque handle to the actual backing. Only certified reads reduce. -/
def backing (reference bytes : ByteMemory) (_ : frame bytes = frame reference) : ByteMemory :=
  bytes

theorem get_backing (reference bytes : ByteMemory) (h : frame bytes = frame reference) (i : Nat) :
    (backing reference bytes h).get? i = if fixed i then reference.get? i else bytes.get? i := by
  split
  · rename_i keep
    have eq := congrArg (fun m : ByteMemory => m[i]?) h
    have unfilter (x : Option Byte) : x.filter (fun _ => true) = x := by cases x <;> rfl
    simpa [frame, keep, unfilter, backing] using eq
  · rfl

private theorem backing_cells (m : ByteMemory) (base width : Nat) :
    Memory.readBacking m base width = readCells m base width := by
  induction width generalizing base with
  | zero => rfl
  | succ n ih => simp only [Memory.readBacking, readCells, ih]

theorem read_backing (reference bytes : ByteMemory) (h : frame bytes = frame reference)
    (base width : Nat) :
    Memory.readBacking (backing reference bytes h) base width =
      if (List.range width).all (fun i => fixed (base + i)) then
        Memory.readBacking reference base width
      else readCells (backing reference bytes h) base width := by
  split
  · rename_i kept
    apply Memory.readBacking_congr
    intro i hi
    rw [get_backing, ite_eq_left (List.all_eq_true.mp kept i (List.mem_range.mpr hi))]
  · exact backing_cells _ _ _

theorem frame_backing (reference bytes : ByteMemory) (h : frame bytes = frame reference) :
    frame (backing reference bytes h) = frame reference := h

theorem frame_install (bytes : ByteMemory) (base : Nat) (data : List Byte) :
    frame (Memory.install bytes base data) =
      if (List.range data.length).all (fun i => !fixed (base + i)) then frame bytes
      else (Memory.install bytes base data).filter (fun i _ => fixed i) := by
  split
  · rename_i removed
    apply Std.ExtHashMap.ext_getElem?
    intro address
    simp only [frame, Std.ExtHashMap.getElem?_filter']
    cases keep : fixed address with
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

/-- Expose the fields and frame to symbolic evaluation without changing the input. -/
theorem saved_eq {b k : Int32} {more : Bool} {steps : Silmaril.X86.Word} {c : Mt.X86.XCfg Unit}
    (h : Saved b more k steps c) :
    c = { c with status := none, ms := ⟨regions,
      restore (backing (initialBytes false b) c.ms.bytes h.2.2.1) (fields more k steps)⟩ } := by
  simp only [backing, restore_eq h.2.2.2, ← h.1, ← h.2.1]
  rfl

end Silmaril.Proofs.Elf.Corpus.SqliteSelectConst.Resume
