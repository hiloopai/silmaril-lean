module

public import Silmaril.Logic.ACL2.Standard.BitUpdate.Defs
public import Silmaril.Logic.ACL2.Standard.BitSelection.Thms
import Silmaril.Proofs.Logic.ACL2.Standard.BitUpdate

@[expose] public section

namespace Silmaril.Logic.ACL2.Standard.Object

theorem logmask_eq (width : Object) :
    logmask width = (integer (-1)).binaryAdd (BitSelection.Source.expt2 width) :=
  Proofs.Logic.ACL2.Standard.BitUpdate.logmask_eq width

/-- The installed field reads from the truncated replacement. All other bits
retain the packed integer fix, including its sign extension. -/
theorem partInstallWidthLow_testBit (value packed width low : Object) (i : Nat) :
    (partInstallWidthLow value packed width low).integerFix.testBit i =
      if low.natRank ≤ i ∧ i - low.natRank < width.natRank then
        (loghead width value).integerFix.testBit (i - low.natRank)
      else packed.integerFix.testBit i :=
  Proofs.Logic.ACL2.Standard.BitUpdate.partInstallWidthLow_testBit value packed width low i

theorem fixedWidthUpdate_testBit (container width offset : Nat) (value packed : Object) (i : Nat) :
    (fixedWidthUpdate container width offset value packed).integerFix.testBit i =
      if offset ≤ i ∧ i - offset < width then
        (loghead (integer width) value).integerFix.testBit (i - offset)
      else (loghead (integer container) packed).integerFix.testBit i := by
  rw [fixedWidthUpdate, partInstallWidthLow_testBit]
  simp only [show ∀ n : Nat, (integer n).natRank = n from fun _ => rfl, loghead,
    integerFix_integer, Int.emod_emod]

end Silmaril.Logic.ACL2.Standard.Object
