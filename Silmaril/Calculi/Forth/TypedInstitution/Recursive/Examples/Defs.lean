module

public import Silmaril.Calculi.Forth.TypedInstitution.Recursive.Frame
public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Examples.Thms

/-! The shared poll dictionary as a model of recursive typed equations. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution.Recursive.Examples

open Elgot Premonoidal.Recursive.Examples

abbrev countdownTarget : Recursive Unit SetM where
  sig := ⟨⟨Bool, Bool, Unit⟩, spec, Premonoidal.Recursive.Examples.sig, Denotation.Examples.rules.dict⟩
  World := Nat
  test := id
  definitions := Premonoidal.Recursive.Examples.definitions
  ops := countdown SetM
  raw := Denotation.relational (Effects.graph (Premonoidal.Recursive.Examples.raw Id))
  realizes := graph_realizes

abbrev identity : ForspElgot.IterHom SetM SetM :=
  ⟨id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

abbrev concrete := Model.concrete Recursive.sig countdownTarget

def call : Arrow .general countdownTarget.sig [] [()] := generalArrow poll

def mark : Arrow .general countdownTarget.sig [] [()] := generalArrow (.cons (.lit true) .nil)

def unfolded : Arrow .general countdownTarget.sig [] [()] :=
  (generalArrow pollBody).seq mark

end Silmaril.Calculi.Forth.TypedInstitution.Recursive.Examples
