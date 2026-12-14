module

public import Silmaril.Calculi.Forth.TypedInstitution.Projection.Thms
public import Silmaril.Calculi.Forth.TypedInstitution.Open.Lift.Thms

/-! The same view on operational runs and on the typed relational functor. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.OpenSystem

open Typed (Shape)
variable {T : Type} {O : OpenSystem T → Shape T → Shape T → Type*}

/-- Start in a live store. A fault may still be observed as an output. -/
def fromLive (view : ∀ d i o, (raw T).Result d → O d i o → Prop)
    (d : OpenSystem T) (i o : Shape T) (xy : d.ReplyAt i × d.ReplyAt o) (z : O d i o) : Prop :=
  match xy.1.val with
  | .ok s => view d i o (s, xy.2.val) z
  | .error _ _ => False

def stackView (d : OpenSystem T) (_i _o : Shape T) (io : (raw T).Result d) :
    Institution.stackOnly.Result d.system :=
  (io.1.stack, io.2.outcome)

/-- Keep the input stack, success stack or fault tag after checking the
input world's invariant. The faulting stack and both worlds are hidden. -/
def stackOnly (T : Type) : Observation .general (sig (T := T)) :=
  (operational T).encode stackView

end Silmaril.Calculi.Forth.TypedInstitution.OpenSystem
