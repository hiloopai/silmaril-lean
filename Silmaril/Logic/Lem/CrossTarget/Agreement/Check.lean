module

public import Silmaril.Logic.Lem.CrossTarget.Agreement.Thms
public import Silmaril.Logic.Lem.Scheduling.Isolation.Check

/-! # Sufficient agreement checks without evaluating either definition or claim -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration Elaboration.Scheduling.Isolation

variable {ss : Sources} {manual : Bool} {u l r : World}

/-- Supply canonical definition keys in dependency order. Use the HOL4
jobs to propose rigid source trees and compare both sets of stored bodies. -/
def Linked.agreement? (d : Linked ss manual) (types : (world d.hol).types = (world d.isa).types)
    (keys : List Key) (fuel := 512) : Option {u // AgreesOn u (world d.hol) (world d.isa)} :=
  (shared? World.initial (jobs d.hol) (world d.hol) (world d.isa) keys fuel).map
    fun s => ⟨s.val, d.agreement types s.property⟩

/-- Both actual terms must implement the left source tree in its frozen
namespace. Rigid inference must also succeed over the agreeing fragment. -/
def AgreesOn.claim? (agree : AgreesOn u l r) (x : Claim l) (y : Claim r) (fuel := 512) :
    Option (PLift (x.run = y.run)) := do
  let ⟨det⟩ ← determined? u x fuel
  let ⟨p⟩ ← ordinary? x fuel
  let ⟨q⟩ ← ordinaryTree? (s := ⟨0, .bool⟩) r x.scope x.source y.term fuel
  return ⟨agree.run x y det p q⟩

/-- Public spellings may differ. The canonical symbol and scheme must
be present in the agreeing fragment. -/
def AgreesOn.value? {t t' reg reg' w w' fs gs} {a : Build t reg w fs} {b : Build t' reg' w' gs}
    (agree : AgreesOn u a.world b.world) {p q s} (x : Shallow.Value a p s) (y : Shallow.Value b q s) :
    Option (PLift (HEq x.apply y.apply)) :=
  if keys : x.key = y.key then
    match found : u.lookup x.key with
    | none => none
    | some ⟨sig, _⟩ =>
      if eq : sig = s then some ⟨by subst sig; exact agree.value x y keys found⟩ else none
  else none

end Silmaril.Logic.Lem.CrossTarget
