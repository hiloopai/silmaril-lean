module

public import Silmaril.Servers.Redis.Data.PackedBitfields.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Data.PackedBitfields

open Silmaril.Servers.Redis (Bytes)
open Silmaril.Servers.Redis.Data (Limits Reply Store)
open Silmaril.Servers.Redis.Data.PackedBitfields

private theorem readMasked (old : BitVec 8) (i j : Nat) (value : Bool)
    (hi : i < 8) (hj : j < 8) :
    (if value then old ||| BitVec.twoPow 8 i else old &&& ~~~(BitVec.twoPow 8 i)).getLsbD j =
      if i = j then value else old.getLsbD j := by
  cases value <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_not, BitVec.getLsbD_twoPow, hi, hj, decide_true, Bool.true_and]
  all_goals by_cases h : i = j <;> simp [h]

theorem readBit_writeBit (bytes : Bytes) (offset bit : Nat) (value : Bool)
    (h : offset / 8 < bytes.length) :
    readBit (writeBit bytes offset value) bit =
      if offset = bit then value else readBit bytes bit := by
  unfold readBit writeBit
  dsimp only
  by_cases hbyte : offset / 8 = bit / 8
  · rw [← hbyte, List.getElem?_set_self h]
    simp only [Option.getD_some, UInt8.toBitVec_ofBitVec]
    rw [readMasked _ _ _ _ (by omega) (by omega)]
    have hbit : 7 - offset % 8 = 7 - bit % 8 ↔ offset = bit := by omega
    simp only [hbit]
  · have hbit : offset ≠ bit := fun he => hbyte (congrArg (· / 8) he)
    simp [List.getElem?_set_ne hbyte, hbit]

theorem readBit_writeBits (bytes : Bytes) (offset bit width : Nat) (source : Nat → Bool)
    (h : offset + width ≤ 8 * bytes.length) :
    readBit (writeBits bytes offset source width) bit =
      if offset ≤ bit ∧ bit < offset + width then source bit else readBit bytes bit := by
  induction width generalizing bytes offset with
  | zero => simp [writeBits]
  | succ width ih =>
    rw [writeBits, ih _ _ (by simpa [writeBit] using
      (show offset + 1 + width ≤ 8 * bytes.length by omega))]
    rw [readBit_writeBit _ _ _ _ (by omega)]
    by_cases he : offset = bit
    · subst bit
      simp
    · have hr : offset + 1 ≤ bit ∧ bit < offset + 1 + width ↔
          offset ≤ bit ∧ bit < offset + (width + 1) := by omega
      simp [he, hr]

private theorem writeBits_length (bytes : Bytes) (offset width : Nat) (source : Nat → Bool) :
    (writeBits bytes offset source width).length = bytes.length := by
  induction width generalizing bytes offset with
  | zero => rfl
  | succ width ih => simp [writeBits, ih, writeBit]

theorem runOps_length (bytes : Bytes) (ops : List PreparedOp) :
    (runOps bytes ops).2.length = bytes.length := by
  induction ops generalizing bytes with
  | nil => rfl
  | cons op ops ih =>
    simp only [runOps, ih]
    cases op with
    | get => rfl
    | mutate =>
      simp only [applyOp]
      split
      · rfl
      · exact writeBits_length ..

theorem getMsbD_readRaw (bytes : Bytes) (offset width i : Nat) (h : i < width) :
    (readRaw bytes offset width).getMsbD i = readBit bytes (offset + i) := by
  induction width generalizing offset i with
  | zero => omega
  | succ width ih =>
    cases i with
    | zero => simp [readRaw]
    | succ i =>
      simpa [readRaw, Nat.add_assoc, Nat.add_comm 1 i] using ih (offset + 1) i (by omega)

theorem readRaw_writeRaw (bytes : Bytes) (offset width : Nat) (value : BitVec width)
    (h : offset + width ≤ 8 * bytes.length) :
    readRaw (writeRaw bytes offset value) offset width = value := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [getMsbD_readRaw _ _ _ _ hi, writeRaw, readBit_writeBits _ _ _ _ _ h]
  simp [hi]

theorem readRaw_writeRaw_disjoint (bytes : Bytes) (start width offset size : Nat)
    (value : BitVec width) (h : start + width ≤ 8 * bytes.length)
    (disjoint : start + width ≤ offset ∨ offset + size ≤ start) :
    readRaw (writeRaw bytes start value) offset size = readRaw bytes offset size := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [getMsbD_readRaw _ _ _ _ hi, getMsbD_readRaw _ _ _ _ hi,
    writeRaw, readBit_writeBits _ _ _ _ _ h]
  exact ite_eq_right (by omega)

theorem read_write (field : Field) (bytes : Bytes) (value : Int) (positive : 0 < field.encoding.width)
    (fit : field.encoding.Fits value) (allocated : field.offset + field.encoding.width ≤ 8 * bytes.length) :
    field.read (field.write bytes value) = value := by
  unfold Field.read Field.write
  rw [readRaw_writeRaw _ _ _ _ allocated]
  unfold Encoding.Fits Encoding.lower Encoding.span at fit
  by_cases signed : field.encoding.signed = true
  · simp [signed] at fit
    rw [signed]
    change (BitVec.ofInt field.encoding.width value).toInt = value
    have hp : (2 : Int) ^ field.encoding.width = 2 ^ (field.encoding.width - 1) * 2 := by
      calc
        _ = (2 : Int) ^ (field.encoding.width - 1 + 1) := by
          congr 1
          omega
        _ = _ := Int.pow_succ ..
    rw [hp] at fit
    exact BitVec.toInt_ofInt_eq_self positive fit.1 (by omega)
  · simp [signed] at fit
    rw [Bool.eq_false_of_not_eq_true signed]
    change ((BitVec.ofInt field.encoding.width value).toNat : Int) = value
    rw [BitVec.toNat_ofInt, Int.natCast_pow]
    change ((value % (2 : Int) ^ field.encoding.width).toNat : Int) = value
    rw [Int.emod_eq_of_lt fit.1 fit.2, Int.toNat_of_nonneg fit.1]

theorem read_write_disjoint (reader writer : Field) (bytes : Bytes) (value : Int)
    (allocated : writer.offset + writer.encoding.width ≤ 8 * bytes.length)
    (disjoint : writer.offset + writer.encoding.width ≤ reader.offset ∨
      reader.offset + reader.encoding.width ≤ writer.offset) :
    reader.read (writer.write bytes value) = reader.read bytes := by
  simp only [Field.read, Field.write, readRaw_writeRaw_disjoint _ _ _ _ _ _ allocated disjoint]

private theorem resolveOverflow_fits (encoding : Encoding) (mode : Overflow) (input value : Int)
    (satHigh : Bool) (h : resolveOverflow encoding mode input satHigh = some value) :
    encoding.Fits value := by
  have hspan : 0 < encoding.span := Int.pow_pos (by decide : (0 : Int) < 2)
  unfold resolveOverflow at h
  split at h
  · injection h with hv
    subst value
    assumption
  · cases mode with
    | fail => contradiction
    | sat =>
      injection h with hv
      subst value
      unfold Encoding.Fits
      split <;> omega
    | wrap =>
      injection h with hv
      subst value
      unfold Encoding.Fits
      constructor
      · have := Int.emod_nonneg (input - encoding.lower) (Int.ne_of_gt hspan)
        omega
      · have := Int.emod_lt_of_pos (input - encoding.lower) hspan
        omega

theorem mutationResult_fits (encoding : Encoding) (mode : Overflow) (mutation : Mutation)
    (old value : Int) (h : mutationResult encoding mode mutation old = some value) :
    encoding.Fits value := by
  cases mutation <;> exact resolveOverflow_fits _ _ _ _ _ h

theorem readBit_grow (bytes : Bytes) (extent bit : Nat) :
    readBit (grow bytes extent) bit = readBit bytes bit := by
  unfold grow
  split
  · unfold readBit
    by_cases h : bit / 8 < bytes.length
    · rw [List.getElem?_append_left h]
    · have hn : bytes[bit / 8]? = none := List.getElem?_eq_none (by omega)
      rw [List.getElem?_append_right (by omega), hn, List.getElem?_replicate]
      split <;> rfl
  · rfl

theorem allocated_of_mem (bytes : Bytes) (ops : List PreparedOp) (field : Field)
    (mode : Overflow) (mutation : Mutation) (h : .mutate field mode mutation ∈ ops) :
    field.offset + field.encoding.width ≤ 8 * (grow bytes (writeExtent ops)).length := by
  have ht : field.byteExtent ≤ writeExtent ops := by
    induction ops with
    | nil => simp at h
    | cons op ops ih =>
      rcases List.mem_cons.mp h with he | hm
      · subst op
        exact Nat.le_max_left ..
      · cases op with
        | get => exact ih hm
        | mutate => exact Nat.le_trans (ih hm) (Nat.le_max_right ..)
  have hl : writeExtent ops ≤ (grow bytes (writeExtent ops)).length := by
    unfold grow
    split
    · simp
      omega
    · omega
  unfold Field.byteExtent at ht
  omega

theorem read_grow (field : Field) (bytes : Bytes) (extent : Nat) :
    field.read (grow bytes extent) = field.read bytes := by
  have h : readRaw (grow bytes extent) field.offset field.encoding.width =
      readRaw bytes field.offset field.encoding.width := by
    apply BitVec.eq_of_getMsbD_eq
    intro i hi
    simp only [getMsbD_readRaw _ _ _ _ hi, readBit_grow]
  simp only [Field.read, h]

theorem applyOp_readback (bytes : Bytes) (field : Field) (mode : Overflow) (mutation : Mutation)
    (value : Int) (positive : 0 < field.encoding.width)
    (allocated : field.offset + field.encoding.width ≤ 8 * bytes.length)
    (h : mutationResult field.encoding mode mutation (field.read bytes) = some value) :
    field.read (applyOp bytes (.mutate field mode mutation)).2 = value := by
  simpa only [applyOp, h] using
    read_write field bytes value positive (mutationResult_fits _ _ _ _ _ h) allocated

theorem applyOp_read_disjoint (bytes : Bytes) (reader writer : Field)
    (mode : Overflow) (mutation : Mutation)
    (allocated : writer.offset + writer.encoding.width ≤ 8 * bytes.length)
    (disjoint : writer.offset + writer.encoding.width ≤ reader.offset ∨
      reader.offset + reader.encoding.width ≤ writer.offset) :
    reader.read (applyOp bytes (.mutate writer mode mutation)).2 = reader.read bytes := by
  simp only [applyOp]
  split
  · rfl
  · exact read_write_disjoint _ _ _ _ allocated disjoint

theorem readOnly_preserves_store (limits : Limits) (store : Store)
    (key : Silmaril.Servers.Redis.Key) (ops : List Op) :
    (step limits store (.bitfieldRo key ops)).2 = store := by
  unfold step execute
  cases hp : prepareOps limits .wrap ops with
  | error => simp [hp]
  | ok prepared =>
    by_cases he : writeExtent prepared = 0
    · cases hs : store.getString key <;> simp [hp, he, hs]
    · simp [hp, he]

theorem prepare_error (limits : Limits) (store : Store) (command : Command)
    {key : Silmaril.Servers.Redis.Key} {ops : List Op} {reason : Error}
    (commandForm : command = .bitfield key ops ∨ command = .bitfieldRo key ops)
    (h : prepareOps limits .wrap ops = .error reason) :
    step limits store command = (.error reason, store) := by
  rcases commandForm with rfl | rfl <;> simp [step, execute, h]

end Silmaril.Proofs.Servers.Redis.Data.PackedBitfields
