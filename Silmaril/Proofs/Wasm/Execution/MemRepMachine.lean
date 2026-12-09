module

public import Silmaril.Wasm.Execution.MemRep.Machine.Defs
public import Silmaril.Wasm.Execution.MemRep.Thms
public import Silmaril.Machine.Memory.Agrees.Thms
public import Silmaril.Machine.Memory.Footprint.Defs
public import Silmaril.Prelude.Footprint.Interval.Defs
import Silmaril.Prelude.Footprint.Thms
import Silmaril.Prelude.PackedNat.Bytes.Thms

public section

namespace Silmaril.Proofs.Wasm.Execution.MemRepMachine

open Silmaril.Wasm.Execution

variable {R : Type} [MemRep R] [LawfulMemRep R]

private theorem get_extract (b : ByteArray) {a n i : Nat} (h : a + n ≤ b.size) (hi : i < n) :
    (b.extract a (a + n)).data[i]? = b.data[a + i]? := by
  simp [ByteArray.data_extract, ByteArray.size_data, Nat.min_eq_left h, hi]

theorem readByte?_toMachine (m : R) (i : Nat) :
    (MemRep.toMachine m).readByte? i = (MemRep.toBytes m).data[i]? := by
  rw [MemRep.toMachine, Machine.Memory.readByte?_ofReader, LawfulMemRep.readBytes_eq,
    Memory.readBytes]
  split
  next h => simpa using get_extract (MemRep.toBytes m) h (by decide : 0 < 1)
  next h =>
    symm
    apply Array.getElem?_eq_none
    rw [ByteArray.size_data]
    omega

theorem exactSupport_toMachine (m : R) :
    Machine.Memory.ExactSupport (Footprint.ofInterval ⟨0, MemRep.size m⟩)
      (MemRep.toMachine m).point := by
  apply Footprint.ext
  intro i
  change i ∈ (MemRep.toMachine m).footprint ↔ 0 ≤ i ∧ i < MemRep.size m
  rw [Machine.Memory.mem_footprint, readByte?_toMachine, LawfulMemRep.size_eq]
  simp [ByteArray.size_data]

theorem toMachine_eq_iff {S : Type} [MemRep S] [LawfulMemRep S] (m : R) (m' : S) :
    MemRep.toMachine m = MemRep.toMachine m' ↔ MemRep.toBytes m = MemRep.toBytes m' := by
  constructor
  · intro h
    apply ByteArray.ext
    apply Array.ext_getElem?
    intro i
    rw [← readByte?_toMachine, ← readByte?_toMachine, h]
  · intro h
    apply Machine.Memory.ext_readByte?
    intro i
    rw [readByte?_toMachine, readByte?_toMachine, h]

theorem toMachine_eq_ofReader (m : KMem) :
    MemRep.toMachine m = Machine.Memory.ofReader m.t.get? := by
  apply Machine.Memory.ext_readByte?
  intro i
  rw [readByte?_toMachine, Machine.Memory.readByte?_ofReader, KBytes.get?_eq _ m.wf]
  exact Array.getElem?_toList.symm

private theorem readBytes?_of_fits (m : R) (s : Span) (h : s.Fits (MemRep.size m)) :
    (MemRep.toMachine m).readBytes? s.start s.length =
      some ((MemRep.toBytes m).extract s.start s.stop).data.toList := by
  rw [LawfulMemRep.size_eq] at h
  change s.start + s.length ≤ (MemRep.toBytes m).size at h
  apply (Machine.Memory.readBytes?_eq_some_iff _ _ _ _).mpr
  constructor
  · simp only [Array.length_toList, ByteArray.size_data, ByteArray.size_extract, Span.stop]
    omega
  · intro i hi
    rw [readByte?_toMachine, Array.getElem?_toList]
    exact (get_extract (MemRep.toBytes m) h hi).symm

theorem readBytes_eq_machine (m : R) (s : Span) :
    (MemRep.readBytes m s.start s.length).map (fun b => b.data.toList) =
      if s.Fits (MemRep.size m) then (MemRep.toMachine m).readBytes? s.start s.length
      else none := by
  rw [LawfulMemRep.readBytes_eq, Memory.readBytes, ← LawfulMemRep.size_eq m]
  simp only [Span.Fits, Span.stop]
  split <;> rename_i bound <;> simp only [bound, ↓reduceIte]
  · rw [readBytes?_of_fits m s bound]
    rfl
  · rfl

theorem load_eq_machine (m : R) (s : Span) :
    MemRep.load m s.start s.length =
      if s.Fits (MemRep.size m) then ((MemRep.toMachine m).readPacked? s).map PackedNat.toBitVec
      else none := by
  rw [LawfulMemRep.load_eq, Memory.load, Memory.readBytes, ← LawfulMemRep.size_eq m]
  simp only [Span.Fits, Span.stop]
  split <;> rename_i bound <;> simp only [bound, ↓reduceIte]
  · have hb := readBytes?_of_fits m s bound
    have len := ((Machine.Memory.readBytes?_eq_some_iff _ _ _ _).mp hb).1
    rw [Machine.Memory.readPacked?, hb, Option.bind_some,
      PackedNat.ofListLE?_eq_some_ofListLEWrap (by omega)]
    simp only [Option.map_some, Option.some.injEq, decodeLE_eq, Span.stop]
    apply BitVec.eq_of_toNat_eq
    simp
  · rfl

end Silmaril.Proofs.Wasm.Execution.MemRepMachine
