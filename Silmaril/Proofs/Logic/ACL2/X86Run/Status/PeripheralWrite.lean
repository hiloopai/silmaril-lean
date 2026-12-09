module

public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Defs
import Silmaril.Logic.ACL2.X86Run.Status.RecordUpdate.Thms
import Silmaril.Logic.ACL2.Standard.BitSelection.Thms
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.Status.PeripheralWrite

open Silmaril.Logic.ACL2.X86Run.Status
open Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite
open Silmaril.Logic.ACL2.Standard Object

theorem appView_writeTimestamp (value state : Object) :
    appView (Timestamp.write value state) = appView state := by
  apply RecordUpdate.readOther fieldRules Tlb.recordFields
  · decide
  · right
    change (integer value.natRank).integerValue?.any (fun n => decide (0 ≤ n)) = true
    rw [(integerValue?_eq_some_iff _ (value.natRank : Int)).mpr rfl]
    simp

theorem appView_byte (index value state : Object) :
    appView (byte index value state) = appView state := by
  apply RecordUpdate.readOther fieldRules Tlb.recordFields
  · intro h
    have key := congrArg Object.car h
    exact (by decide : appViewKey ≠ memKey) key
  · right
    have fixed : fixByte value = integer (fixByte value).integerFix := by
      simp [fixByte, loghead, integerFix_integer]
    have range : 0 ≤ (fixByte value).integerFix ∧ (fixByte value).integerFix < (2 : Int)^8 :=
      loghead_range (integer 8) value.ifix
    have upper : (fixByte value).integerFix < 256 := range.2
    change unsignedByteP 8 (fixByte value) = true
    simp [unsignedByteP, (integerValue?_eq_some_iff _ _).mpr fixed, range.1, upper]

end Silmaril.Proofs.Logic.ACL2.X86Run.Status.PeripheralWrite
