module

public import Silmaril.Logic.ACL2.X86Run.WithStep.LinearAddressInputs.Check
import Silmaril.Logic.ACL2.Standard.Objects.Thms

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.LinearAddressInputs

open Standard Object Status

theorem member_equation (continuation : Translate) (value values : Object) :
    memberEqual value values = eval continuation Source.memberFormals Source.member
      (by decide) ![value, values] := by cases values <;> rfl

/-- The translated prefix preserves its lexical bindings and exact three-argument call. -/
theorem translateWith_equation (continuation : Translate) (address access state : Object) :
    translateWith continuation address access state =
      eval continuation Source.translationPrefixFormals Source.translationPrefix
        (by decide) ![address, access, state] := rfl

theorem applicationView_error (continuation : Translate) (address access state : Object)
    (view : appView state ≠ nil) :
    translateWith continuation address access state = ofList [truth, integer 0, state] := by
  simp [translateWith, Object.logicalNot, Object.equal, ofBool, view]

theorem systemView_inputs (continuation : Translate) (address access state : Object)
    (view : appView state = nil) :
    translateWith continuation address access state =
      continuation (normalizeAddress address) (normalizeAccess access) state := by
  simp [translateWith, Object.logicalNot, Object.equal, ofBool, view]

end Silmaril.Logic.ACL2.X86Run.WithStep.LinearAddressInputs
