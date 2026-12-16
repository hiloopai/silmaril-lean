module

public import Silmaril.Prelude.CEnum.Defs
import Silmaril.Prelude.CEnum.Derive

/-! Check private consumers, table validation and rollback on conflicts. -/

open Silmaril

inductive Pair where | a | b

/-- error: duplicate enum code 16 -/
#guard_msgs in
attribute [c_enum UInt16 (a = 16, b = 0x10)] Pair

/-- error: duplicate constructor 'a' -/
#guard_msgs in
attribute [c_enum UInt16 (a = 0, a = 1)] Pair

/-- error: missing code for 'b' -/
#guard_msgs in
attribute [c_enum UInt16 (a = 0)] Pair

/-- error: unknown constructor 'c' -/
#guard_msgs in
attribute [c_enum UInt16 (a = 0, c = 1)] Pair

/-- error: code 256 out of range for UInt8 -/
#guard_msgs in
attribute [c_enum UInt8 (a = 0, b = 256)] Pair

/-- error: code -1 out of range for UInt32 -/
#guard_msgs in
attribute [c_enum UInt32 (a = 0, b = -1)] Pair

/-- error: code -129 out of range for Int8 -/
#guard_msgs in
attribute [c_enum Int8 (a = -129, b = 0)] Pair

/-- error: code 32768 out of range for Int16 -/
#guard_msgs in
attribute [c_enum Int16 (a = 0, b = 32768)] Pair

/-- error: expected Int8/16/32/64 or UInt8/16/32/64 -/
#guard_msgs in
attribute [c_enum Float (a = 0, b = 1)] Pair

/-- error: flag 0 must have exactly one set bit -/
#guard_msgs in
attribute [c_enum UInt8 (a = 0, b = 1) flags] Pair

/-- error: flag 3 must have exactly one set bit -/
#guard_msgs in
attribute [c_enum UInt8 (a = 1, b = 3) flags] Pair

instance : CLayout.HasType Pair := ⟨.leaf .short⟩

/-- error: already has an instance of CLayout.HasType Pair -/
#guard_msgs in
attribute [c_enum UInt8 (a = 0, b = 1)] Pair

#check_failure Pair.instCEnum
#check_failure Pair.instCoeCode
example : CLayout.HasType.ty Pair = .leaf .short := rfl

/-- error: expected a nonempty, non-indexed, single inductive type -/
#guard_msgs in
@[c_enum UInt8 (zero = 0)]
inductive Indexed : Nat → Type where | zero : Indexed 0

/-- error: expected an inductive in Type -/
#guard_msgs in
@[c_enum UInt8 (yes = 1)]
inductive Fact : Prop where | yes

-- Private tag equality must compile with the same argument types in both
-- the local and exported compiler environments.
@[c_enum UInt8 (a = 1, b = 2)]
private inductive Hidden where | a (x : Nat) | b

@[c_enum UInt8 (a = 1, b = 2)]
inductive Implicit where | a (x : Nat) | b

def sameHidden (x y : Hidden.Tag) : Bool := decide (x = y)
def hiddenIndex (x : Hidden) : Fin 2 := CEnum.variant x
def implicitName (i : Fin 2) : String := CEnum.nameAt Implicit i
example : hiddenIndex (.a 17) = 0 := rfl
example : implicitName 1 = "b" := rfl
def sameImplicit (x y : Implicit.Tag) : Bool := decide (x = y)

example : sameHidden Hidden.Tag.a Hidden.Tag.a = true := by decide
example : sameImplicit Implicit.Tag.a Implicit.Tag.b = false := by decide
example : Hidden.Tag.a ≠ Hidden.Tag.b := by decide
example : Implicit.Tag.a ≠ Implicit.Tag.b := by decide
example (x : Hidden) : (x : UInt8) = CEnum.flatten x := rfl
example : CEnum.decode (T := Implicit) (1 : UInt8) = some Implicit.Tag.a := by decide

inductive Existing where | first | second

section
local instance : CoeTC Existing UInt8 := ⟨fun _ => 99⟩
/-- error: existing coercion from Existing to UInt8 -/
#guard_msgs in
attribute [c_enum UInt8 (first = 1, second = 2)] Existing
end

section
local instance : CoeDep Existing Existing.first UInt8 := ⟨99⟩
/-- error: existing dependent coercion from Existing to UInt8 -/
#guard_msgs in
attribute [c_enum UInt8 (first = 1, second = 2)] Existing
end

section
local instance : Coe Existing UInt8 := ⟨fun _ => 99⟩
/-- error: existing coercion from Existing to UInt8 -/
#guard_msgs in
attribute [c_enum UInt8 (first = 1, second = 2)] Existing
end

-- The local casts are gone and all rejected derivations rolled back.
attribute [c_enum UInt8 (first = 1, second = 2)] Existing
example : (Existing.first : UInt8) = CEnum.flatten Existing.first := rfl

public inductive Legacy where | a (x : Nat) | b

section
local instance : Coe Legacy UInt16 := ⟨fun _ => 99⟩
/-- error: existing coercion from Legacy to UInt16 -/
#guard_msgs in
attribute [c_enum UInt16 (a = 1, b = 2)] Legacy
end

section
local instance : CoeDep Legacy (Legacy.a 42) UInt16 := ⟨99⟩
/-- error: existing dependent coercion from Legacy to UInt16 -/
#guard_msgs in
attribute [c_enum UInt16 (a = 1, b = 2)] Legacy
end

#check_failure Legacy.Tag
#check_failure Legacy.instCEnum

namespace Silmaril.CEnum.Diagnostics

-- Only Defs is public. Importers can use the new instances without Derive.
@[c_enum UInt16 (item = 71, empty = 3)]
public inductive Exported where | item (x : UInt8) | empty

-- Keep this declaration public and never retry it with a valid table.
-- The importing audit checks that no fallback axiom or instance escaped.
public inductive T where | a.b | c.b | «a.b»
/-- error: unknown constructor 'b' -/
#guard_msgs in
attribute [c_enum UInt8 (b = 31, «a.b» = 2)] T
#check_failure T.instCEnum

/-- error: missing code for 'c.b' -/
#guard_msgs in
attribute [c_enum UInt8 (a.b = 31, «a.b» = 2)] T
#check_failure T.instCEnum

/-- error: duplicate constructor 'a.b' -/
#guard_msgs in
attribute [c_enum UInt8 (a.b = 31, a.«b» = 7, «a.b» = 2)] T
#check_failure T.instCEnum

/-- error: duplicate enum code 31 -/
#guard_msgs in
attribute [c_enum UInt8 (a.b = 31, c.b = 31, «a.b» = 2)] T
#check_failure T.instCEnum
#check_failure T.instCoeCode
#check_failure T.instHasType

-- Force a failure during kernel checking, after the payload tag exists.
-- This correct but opaque equality prevents the table proof from reducing.
public inductive Late where | a (x : Nat) | b
public opaque byteEq : DecidableEq UInt8 := inferInstance

section
attribute [local instance 2000] byteEq
#guard_msgs (drop error) in
attribute [c_enum UInt8 (a = 1, b = 2)] Late
#check_failure Late.Tag
#check_failure Late.Tag.instCEnum
#check_failure Late.instCEnum
end

-- The final source ordinal collides after its tag and all other instances exist.
public inductive Conflict where | a (x : Nat) | b
public def Conflict.instOrdinal := 17

#guard_msgs (drop error) in
attribute [c_enum UInt8 (a = 1, b = 2)] Conflict
#check_failure Conflict.Tag
#check_failure Conflict.Tag.instStored
#check_failure Conflict.instCEnum
#check_failure Conflict.instCoeTag
example : Conflict.instOrdinal = 17 := rfl

-- A name collision on the second constructor must undo the first pattern
-- abbreviation, the family, and all instances without disturbing the user.
public inductive Clash where | a | b
public def Clash.Kind.b := 23
#guard_msgs (drop error) in
attribute [c_enum UInt8 (a = 7, b = 1) tags = Kind] Clash
#check_failure Clash.Kind.a
#check_failure Clash.VariantFamily
#check_failure Clash.instFinite
#check_failure Clash.instCEnum
example : Clash.Kind.b = 23 := rfl

end Silmaril.CEnum.Diagnostics

namespace NestedNames

@[c_enum UInt8 (c.b = 7, «a.b» = 2, a.b = 31)]
inductive Complete where | a.b | c.b | «a.b»
example : Complete.VariantTag.a.b = Complete.a.b := rfl
example : Complete.VariantTag.«a.b» = Complete.«a.b» := rfl
example : CEnum.flatten Complete.a.b = (31 : UInt8) := rfl
example : CEnum.decode (T := Complete) (7 : UInt8) = some Complete.c.b := rfl
example : CEnum.decode (T := Complete) (2 : UInt8) = some Complete.«a.b» := rfl

inductive Payload where | a.b (x : Nat) | c.b | «a.b»
/-- error: unknown constructor 'b' -/
#guard_msgs in
attribute [c_enum UInt8 (b = 31, «a.b» = 2)] Payload
#check_failure Payload.Tag
#check_failure Payload.instCEnum

attribute [c_enum UInt8 («a.b» = 2, c.b = 7, a.b = 31)] Payload
example (x : Nat) : (Payload.a.b x : Payload.Tag) = Payload.Tag.a.b := rfl
example : CEnum.decode (T := Payload) (7 : UInt8) = some Payload.Tag.c.b := by decide
example : CEnum.nameAt Payload (0 : Fin 3) = "a.b" := rfl
example : CEnum.nameAt Payload (1 : Fin 3) = "c.b" := rfl
example : CEnum.nameAt Payload (2 : Fin 3) = "«a.b»" := rfl
example : (Payload.Tag.«a.b» : UInt8) = 2 := rfl

inductive Solo where | a.b
/-- error: unknown constructor 'b' -/
#guard_msgs in
attribute [c_enum UInt8 (b = 31)] Solo

attribute [c_enum UInt8 (a.b = 31)] Solo
example : (Solo.a.b : UInt8) = 31 := rfl

inductive Quoted where | «a.b»
/-- error: unknown constructor 'a.b' -/
#guard_msgs in
attribute [c_enum UInt8 (a.b = 2)] Quoted

attribute [c_enum UInt8 («a.b» = 2)] Quoted
example : (Quoted.«a.b» : UInt8) = 2 := rfl

-- A real short name must not also supply the code of a nested constructor.
inductive Shadow where | b | a.b | «a.b»
/-- error: missing code for 'a.b' -/
#guard_msgs in
attribute [c_enum UInt8 (b = 31, «a.b» = 2)] Shadow

attribute [c_enum UInt8 (b = 31, «a.b» = 2, a.b = 5)] Shadow
example : (Shadow.b : UInt8) = 31 ∧ (Shadow.a.b : UInt8) = 5 := ⟨rfl, rfl⟩

end NestedNames
