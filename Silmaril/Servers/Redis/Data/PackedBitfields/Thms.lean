module

public import Silmaril.Servers.Redis.Data.PackedBitfields.Defs
import Silmaril.Proofs.Servers.Redis.Data.PackedBitfields.Basic

public section

namespace Silmaril.Servers.Redis.Data.PackedBitfields

theorem readBit_writeBit (bytes : Bytes) (offset bit : Nat) (value : Bool)
    (allocated : offset / 8 < bytes.length) :
    readBit (writeBit bytes offset value) bit =
      if offset = bit then value else readBit bytes bit :=
  Proofs.Servers.Redis.Data.PackedBitfields.readBit_writeBit bytes offset bit value allocated

theorem readRaw_writeRaw (bytes : Bytes) (offset width : Nat) (value : BitVec width)
    (allocated : offset + width ≤ 8 * bytes.length) :
    readRaw (writeRaw bytes offset value) offset width = value :=
  Proofs.Servers.Redis.Data.PackedBitfields.readRaw_writeRaw bytes offset width value allocated

theorem readRaw_writeRaw_disjoint (bytes : Bytes) (start width offset size : Nat)
    (value : BitVec width) (allocated : start + width ≤ 8 * bytes.length)
    (disjoint : start + width ≤ offset ∨ offset + size ≤ start) :
    readRaw (writeRaw bytes start value) offset size = readRaw bytes offset size :=
  Proofs.Servers.Redis.Data.PackedBitfields.readRaw_writeRaw_disjoint
    bytes start width offset size value allocated disjoint

theorem read_write (field : Field) (bytes : Bytes) (value : Int) (positive : 0 < field.encoding.width)
    (fit : field.encoding.Fits value) (allocated : field.offset + field.encoding.width ≤ 8 * bytes.length) :
    field.read (field.write bytes value) = value :=
  Proofs.Servers.Redis.Data.PackedBitfields.read_write field bytes value positive fit allocated

theorem read_grow (field : Field) (bytes : Bytes) (extent : Nat) :
    field.read (grow bytes extent) = field.read bytes :=
  Proofs.Servers.Redis.Data.PackedBitfields.read_grow field bytes extent

/-- Every mutation in the plan fits after the command's zero-fill pass. -/
theorem allocated_of_mem (bytes : Bytes) (ops : List PreparedOp) (field : Field)
    (mode : Overflow) (mutation : Mutation) (h : .mutate field mode mutation ∈ ops) :
    field.offset + field.encoding.width ≤ 8 * (grow bytes (writeExtent ops)).length :=
  Proofs.Servers.Redis.Data.PackedBitfields.allocated_of_mem bytes ops field mode mutation h

/-- Each prefix of the plan preserves the allocation made before the first slot. -/
theorem runOps_length (bytes : Bytes) (ops : List PreparedOp) :
    (runOps bytes ops).2.length = bytes.length :=
  Proofs.Servers.Redis.Data.PackedBitfields.runOps_length bytes ops

theorem mutationResult_fits (encoding : Encoding) (mode : Overflow) (mutation : Mutation)
    (old value : Int) (h : mutationResult encoding mode mutation old = some value) :
    encoding.Fits value :=
  Proofs.Servers.Redis.Data.PackedBitfields.mutationResult_fits encoding mode mutation old value h

theorem applyOp_readback (bytes : Bytes) (field : Field) (mode : Overflow) (mutation : Mutation)
    (value : Int) (positive : 0 < field.encoding.width)
    (allocated : field.offset + field.encoding.width ≤ 8 * bytes.length)
    (h : mutationResult field.encoding mode mutation (field.read bytes) = some value) :
    field.read (applyOp bytes (.mutate field mode mutation)).2 = value :=
  Proofs.Servers.Redis.Data.PackedBitfields.applyOp_readback
    bytes field mode mutation value positive allocated h

/-- A write and a read may share a byte as long as their bit intervals are disjoint. -/
theorem applyOp_read_disjoint (bytes : Bytes) (reader writer : Field)
    (mode : Overflow) (mutation : Mutation)
    (allocated : writer.offset + writer.encoding.width ≤ 8 * bytes.length)
    (disjoint : writer.offset + writer.encoding.width ≤ reader.offset ∨
      reader.offset + reader.encoding.width ≤ writer.offset) :
    reader.read (applyOp bytes (.mutate writer mode mutation)).2 = reader.read bytes :=
  Proofs.Servers.Redis.Data.PackedBitfields.applyOp_read_disjoint
    bytes reader writer mode mutation allocated disjoint

theorem readOnly_preserves_store (limits : Limits) (store : Store) (key : Key) (ops : List Op) :
    (step limits store (.bitfieldRo key ops)).2 = store :=
  Proofs.Servers.Redis.Data.PackedBitfields.readOnly_preserves_store limits store key ops

theorem prepare_error (limits : Limits) (store : Store) (command : Command)
    {key : Key} {ops : List Op} {reason : Error}
    (commandForm : command = .bitfield key ops ∨ command = .bitfieldRo key ops)
    (h : prepareOps limits .wrap ops = .error reason) :
    step limits store command = (.error reason, store) :=
  Proofs.Servers.Redis.Data.PackedBitfields.prepare_error limits store command commandForm h

theorem applyOp_failed_mutation (bytes : Bytes) (field : Field) (mode : Overflow)
    (mutation : Mutation) (h : mutationResult field.encoding mode mutation (field.read bytes) = none) :
    applyOp bytes (.mutate field mode mutation) = (.null, bytes) := by
  simp [applyOp, h]

/-- After a null slot the remaining operations run against the same prepared buffer. -/
theorem runOps_failed_mutation (bytes : Bytes) (field : Field) (mode : Overflow)
    (mutation : Mutation) (rest : List PreparedOp)
    (h : mutationResult field.encoding mode mutation (field.read bytes) = none) :
    runOps bytes (.mutate field mode mutation :: rest) =
      (.null :: (runOps bytes rest).1, (runOps bytes rest).2) := by
  simp [runOps, applyOp_failed_mutation _ _ _ _ h]

theorem atomic_deterministic {limits : Limits} {store next₁ next₂ : Store} {command : Command}
    {reply₁ reply₂ : Response} (h₁ : atomic limits store command reply₁ next₁)
    (h₂ : atomic limits store command reply₂ next₂) : (reply₁, next₁) = (reply₂, next₂) :=
  h₁.symm.trans h₂

end Silmaril.Servers.Redis.Data.PackedBitfields
