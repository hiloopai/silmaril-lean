module

public import Silmaril.Calculi.Forth.TypedInstitution.Open.Thms
public import Silmaril.Calculi.Forth.TypedInstitution.Machine.Thms

/-! The pure typed machine as an open system with an inert world. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution

open CategoryTheory
open Typed (Shape)

variable {T : Type} {X Y : Signature T} {i o : Shape T}

def Dialect.lift (d : Dialect T) : OpenSystem T where
  system := .ofPresentation d.impl
  typing := d.spec
  calls := d.calls
  policy := .safe
  checked := d.checked
  preserves := Typed.Open.ofMachine_preserves d.implements.safe

def Model.lift (m : Model X (Dialect.sig (T := T))) : Model X (OpenSystem.sig (T := T)) :=
  ⟨m.target.lift, m.names⟩

theorem Model.lift_reduct (f : X ⟶ Y) (m : Model Y (Dialect.sig (T := T))) :
    (m.reduct f).lift = m.lift.reduct f := rfl

end Silmaril.Calculi.Forth.TypedInstitution
