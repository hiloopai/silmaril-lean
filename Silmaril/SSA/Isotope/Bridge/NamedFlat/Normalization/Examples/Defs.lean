module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Institution.Thms

/-! # A checked loop with a writable bit and a stateful nondeterministic poll -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Normalization.Examples

open Silmaril.SSA.LambdaRTL (CFG)
open LambdaSSA.Semantics.Interaction.Typed (AtomValues typeModel)
open LambdaSSA.Semantics.Interaction.Typed.Ordered
open Silmaril.Isotope.Semantics (encodeValue)

abbrev Sorts := PUnit.{2}
abbrev Name := ULift.{1} Bool
abbrev Counter := ULift.{1} Nat

instance : AtomValues Sorts := ⟨fun _ => Sorts⟩
attribute [local instance] typeModel

def bit : Ty Sorts := .coprod .unit .unit
def reply : Ty Sorts := .coprod .unit bit
def sig : FlatInstitution.Signature.{0, 1} Sorts where
  Instr := PUnit.{2}
  hasTy := ⟨fun _ => .unit, fun _ => reply⟩
  hasEff := ⟨fun _ => true⟩

def port : Entry.Interface Sorts Name Name where
  slots := 1
  context := .snoc .nil bit
  names _ := ⟨false⟩
  distinct _ _ _ := Subsingleton.elim _ _
  exits := [⟨true⟩]
  external _ := bit

/-- A left reply returns the register. A right reply overwrites it with
the supplied bit and takes the back edge. -/
def poll : CFG Name Name sig.Instr :=
  ⟨.term (.br ⟨false⟩ .unit),
    [(⟨false⟩, ⟨⟨true⟩, .term (.case (.app PUnit.unit .unit)
      ⟨true⟩ (.br ⟨true⟩ (.var ⟨false⟩)) ⟨false⟩ (.br ⟨false⟩ .unit))⟩)]⟩

def admitted : Entry.RTL sig port :=
  (Entry.RTL.admit poll (fun _ => .product .unit (.product bit .unit))).get (by decide)

def initial : Institution.Input port := (PUnit.unit, .inl PUnit.unit)

/-- Every reply is possible. Each primitive invocation increments the counter. -/
def tick : May Counter (Ty.denote (AtomValues.carrier (κ := Sorts)) reply) :=
  fun s => { p | p.2.down = s.down + 1 }

def clockModel : Institution.Model (May Counter) sig where
  raw _ _ := tick >>= fun x => pure (encodeValue (AtomValues.carrier (κ := Sorts)) reply x)
  realizes _ := ⟨fun _ => tick, fun _ => rfl, fun impossible => Bool.noConfusion impossible⟩

/-- This body has no outward branch. -/
def spin : CFG Name Name sig.Instr :=
  ⟨.term (.br ⟨false⟩ .unit), [(⟨false⟩, ⟨⟨true⟩, .term (.br ⟨false⟩ .unit)⟩)]⟩

def spinning : Entry.RTL sig port :=
  (Entry.RTL.admit spin (fun _ => .product .unit .unit)).get (by decide)

/-- An empty relation for the effectful poll. -/
def blocked : Institution.Model (May Counter) sig where
  raw _ _ := stuck
  realizes _ := ⟨fun _ => stuck, fun _ => (stuck_bind _).symm, fun h => Bool.noConfusion h⟩

/-- An exit list with two occurrences of the same name. -/
def repeated : Entry.Interface Sorts Name Name :=
  { port with exits := [⟨true⟩, ⟨true⟩], external := fun _ => bit }

def second : EntryInstitution.Table sig repeated.context repeated.external where
  blocks := 0
  internal := Fin.elim0
  code := ⟨.br ⟨1, by decide⟩ (.bv ⟨0, by decide⟩), Fin.elim0⟩
  typed := check_sound _ _ _ _ (by decide)

end Silmaril.Isotope.Bridge.NamedFlat.Normalization.Examples
