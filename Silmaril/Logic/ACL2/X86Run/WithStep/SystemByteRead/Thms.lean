module

public import Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead.Check
import Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.SystemByteRead

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead

open Standard Object

theorem addresses_zero_equation (bindings : Bindings) (address access state : Object) :
    noAddresses state = evalAddresses bindings (integer 0) address access state := rfl

/-- Count one uses only the count-zero recursive equation and the supplied translation. -/
theorem addresses_one_equation (bindings : Bindings)
    (atZero : ∀ address access state, bindings.addresses (integer 0) address access state = noAddresses state)
    (address access state : Object) :
    addressesAtOne bindings.translate address access state =
      evalAddresses bindings (integer 1) address access state :=
  Proofs.Logic.ACL2.X86Run.WithStep.SystemByteRead.addresses_one_equation bindings atZero address access state

theorem finish_equation (bindings : Bindings) (count address access state : Object) :
    finish (bindings.addresses count address access state) bindings.physical =
      evalSystem bindings count address access state := rfl

/-- The RB system branch at count one with explicit address translation and physical read. -/
theorem system_one_equation (translate : Translate) (readPhysical : ReadPhysical) (address access state : Object) :
    systemAtOne translate readPhysical address access state =
      evalSystem ⟨translate, evalAddresses (fromZero translate readPhysical), readPhysical⟩
        (integer 1) address access state := by
  rw [← finish_equation]
  exact congrArg (fun result => finish result readPhysical)
    (addresses_one_equation (fromZero translate readPhysical) (fun _ _ _ => rfl) address access state)

end Silmaril.Logic.ACL2.X86Run.WithStep.SystemByteRead
