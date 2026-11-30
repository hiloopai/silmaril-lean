module

import Silmaril.Servers.Redis.Data.PackedBitfields.Thms

namespace Silmaril.Servers.Redis.Data.PackedBitfields

private def key : Key := [42]
private def empty : Store := Store.empty
private def unsigned (width : Nat) : Option Encoding := some ⟨false, width⟩
private def signed (width : Nat) : Option Encoding := some ⟨true, width⟩

example :
    let (reply, store) := step Limits.default empty (.bitfield key [
      .set (unsigned 5) (.bit 7) (some 23),
      .get (signed 5) (.bit 7),
      .get (unsigned 8) (.index 1)])
    (reply, store key) = (.ok (.array [.integer 0, .integer (-9), .integer 112]),
      some (.string [1, 112])) := rfl

example :
    let (reply, store) := step Limits.default empty (.bitfield key [
      .overflow (some .fail),
      .set (unsigned 1) (.bit 63) (some 2),
      .get (unsigned 8) (.bit 56),
      .incrby (unsigned 1) (.bit 0) (some 1)])
    (reply, store key) = (.ok (.array [.null, .integer 0, .integer 1]),
      some (.string [128, 0, 0, 0, 0, 0, 0, 0])) := rfl

example :
    let (reply, store) := step Limits.default empty (.bitfield key [
      .overflow (some .fail), .set (unsigned 1) (.bit 63) (some 2)])
    (reply, store key) = (.ok (.array [.null]), some (.string (List.replicate 8 0))) := rfl

example :
    step Limits.default empty (.bitfield key [
      .set (unsigned 1) (.bit 63) (some 1),
      .get (unsigned 64) (.bit 0)]) = (.error .invalidEncoding, empty) := rfl

example :
    step Limits.default empty (.bitfieldRo key [
      .set (signed 1) (.bit 63) none]) = (.error (.data .invalidInteger), empty) := rfl

example :
    step Limits.default (empty.write key (some (.list [] []))) (.bitfieldRo key [
      .set (signed 1) (.bit 63) (some 0)]) =
      (.error .readOnly, empty.write key (some (.list [] []))) := rfl

set_option maxRecDepth 1024 in
example :
    step Limits.default empty (.bitfieldRo key [
      .overflow (some .sat), .get (signed 64) (.bit 7)]) = (.ok (.array [.integer 0]), empty) := rfl

example :
    (step Limits.default empty (.bitfield key [
      .overflow (some .sat), .set (signed 8) (.bit 0) (some (-(2 ^ 63))),
      .get (signed 8) (.bit 0), .set (unsigned 8) (.bit 0) (some (-1)),
      .get (unsigned 8) (.bit 0), .incrby (unsigned 8) (.bit 0) (some (-(2 ^ 63)))])).1 =
      .ok (.array [.integer 0, .integer 127, .integer 127, .integer 255, .integer 0]) := rfl

#print axioms readBit_writeBit
#print axioms readRaw_writeRaw
#print axioms readRaw_writeRaw_disjoint
#print axioms read_write
#print axioms read_grow
#print axioms allocated_of_mem
#print axioms runOps_length
#print axioms mutationResult_fits
#print axioms applyOp_readback
#print axioms applyOp_read_disjoint
#print axioms readOnly_preserves_store
#print axioms prepare_error
#print axioms applyOp_failed_mutation
#print axioms runOps_failed_mutation
#print axioms atomic_deterministic

end Silmaril.Servers.Redis.Data.PackedBitfields
