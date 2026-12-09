module

import Silmaril.SSA.Sail.Structured.Records.Thms

/-! # Updating a flag in an immutable nested record -/

namespace Silmaril.Sail.Structured.Records.Examples

inductive Scalar where
  | flag | byte

def Cell : Scalar → Type
  | .flag => Bool
  | .byte => UInt8

def flags : PrimitiveSchema Scalar :=
  ⟨⟨"Flags", ["carry", "zero"], by decide⟩, fun _ => .flag⟩

def carry : Field flags.layout := ⟨"carry", by decide⟩
def zero : Field flags.layout := ⟨"zero", by decide⟩

def bits (c z : Bool) : Record flags Cell :=
  ⟨fun f => if f = carry then c else z⟩

example : flags.layout.find? "carry" = some carry := by decide
example : flags.layout.find? "noSuchField" = none := by decide
example : (Layout.make? "Bad" ["carry", "carry"]).isNone := by decide

example : flags.layout.checkLabels ["zero", "carry"] := by decide
example : flags.layout.checkLabels ["zero"] = false := by decide
example : flags.layout.checkLabels ["carry", "carry"] = false := by decide
example : flags.layout.checkLabels ["carry", "zero", "extra"] = false := by decide

-- Identical labels and types, distinct declaration.
def other : PrimitiveSchema Scalar :=
  ⟨⟨"Other", flags.layout.labels, flags.layout.unique⟩, fun _ => .flag⟩

example : flags.embed.asCode ≠ other.embed.asCode := GeneralSchema.asCode_ne (by decide)

example (r : Record flags Cell) (b : Bool) :
    (r.set carry b).embed = r.embed.set carry (.scalar b) :=
  r.embed_set carry b

-- State has two different field types. Only a general schema can use
-- the nominal Flags code as the type of its first field.
def stateCode : Bool → Code Scalar
  | true => flags.embed.asCode
  | false => .scalar .byte

def state : GeneralSchema Scalar :=
  ⟨⟨"State", ["flags", "pc"], by decide⟩, fun f => stateCode (f.label == "flags")⟩

def status : Field state.layout := ⟨"flags", by decide⟩
def pc : Field state.layout := ⟨"pc", by decide⟩

def stateField (f : Record flags Cell) (addr : UInt8) : (b : Bool) → Value Cell (stateCode b)
  | true => f.embed.pack
  | false => .scalar addr

def initial (f : Record flags Cell) (addr : UInt8) : Record state (Value Cell) :=
  ⟨fun k => stateField f addr (k.label == "flags")⟩

def readFlags (r : Record state (Value Cell)) : Record flags.embed (Value Cell) :=
  (r.get status).unpack

-- Value-level counterpart of {s with flags = {s.flags with carry = b}}.
def setCarry (r : Record state (Value Cell)) (b : Bool) : Record state (Value Cell) :=
  r.set status ((readFlags r).set carry (.scalar b)).pack

example (f : Record flags Cell) (addr : UInt8) (b : Bool) :
    readFlags (setCarry (initial f addr) b) = (f.set carry b).embed :=
  (f.embed_set carry b).symm

example (c z b : Bool) (addr : UInt8) :
    let before := initial (bits c z) addr
    let after := setCarry before b
    (readFlags after).get carry = .scalar b ∧
    (readFlags after).get zero = .scalar z ∧
    after.get pc = .scalar addr ∧
    (readFlags before).get carry = .scalar c := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Silmaril.Sail.Structured.Records.Examples
