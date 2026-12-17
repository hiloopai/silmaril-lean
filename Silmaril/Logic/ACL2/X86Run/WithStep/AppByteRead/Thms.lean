module

public import Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead.Check
import Silmaril.Proofs.Logic.ACL2.X86Run.WithStep.AppByteRead

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead

open Standard Object Status

theorem n48_equation (recur : Read) (address : Object) :
    n48 address = eval recur Source.n48Formals Source.n48 (by decide) (fun _ => address) := rfl

theorem rvm_equation (recur : Read) (address state : Object) :
    rvm address state = eval recur Source.rvmFormals Source.rvm (by decide) ![address, state] := rfl

/-- A zero-length call returns the unchanged state independently of the recursive interpretation. -/
theorem zero_equation (recur : Read) (address access state : Object) :
    emptyRead state = evalRb1 recur (integer 0) address access state := rfl

/-- The count-one source body's recursive call needs only the count-zero equation. -/
theorem one_equation (recur : Read)
    (atZero : ∀ address access state, recur (integer 0) address access state = emptyRead state)
    (address access state : Object) :
    one address state = evalRb1 recur (integer 1) address access state :=
  Proofs.Logic.ACL2.X86Run.WithStep.AppByteRead.one_equation recur atZero address access state

/-- The view dispatch consumes the count-one source evaluation, with the system result supplied. -/
theorem selectView_equation (address access state system : Object) :
    selectView address state system = evalRbOne address access state system :=
  Proofs.Logic.ACL2.X86Run.WithStep.AppByteRead.selectView_equation address access state system

/-- The source RB projection has the checked concrete result whenever APP-VIEW is true. -/
theorem rb_application_view (address access state system : Object) (view : appView state ≠ nil) :
    one address state = evalRbOne address access state system := by
  rw [← selectView_equation, selectView, ite_eq_right view]

end Silmaril.Logic.ACL2.X86Run.WithStep.AppByteRead
