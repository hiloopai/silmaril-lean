module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress.Check
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress

open Silmaril.Logic.ACL2.Standard Object
open Silmaril.Logic.ACL2.X86Run.Status
open Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress

theorem address_equation (read : Read) (linear base : Object) :
    entryAddress linear base = eval read Source.addressFormals Source.address (by rfl) ![linear, base] := by
  change entryAddress linear base =
    if (if ofBool (unsignedByteP 52 base) = nil then nil
        else (loghead (integer 12) base).equal (integer 0)) = nil then integer 0
    else partInstallWidthLow (partSelectLowHigh linear (integer 39) (integer 47)) base
      (integer 9) (integer 3)
  cases h : unsignedByteP 52 base <;>
    by_cases hBase : loghead (integer 12) base = integer 0 <;>
    simp [entryAddress, h, hBase, equal, ofBool]

end Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress
