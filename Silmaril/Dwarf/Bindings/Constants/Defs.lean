module

public import Silmaril.Dwarf.Bindings.Sections.Defs

/-! # Concrete DW_AT_const_value storage, DWARF 4/5 §§4.1, 7.5 -/

@[expose] public section
namespace Silmaril.Dwarf.Bindings

namespace Constant

/-- Interpretation of fixed data forms comes from an independent type or ABI map. -/
inductive Mode where
  | unsigned | signed | raw
  deriving DecidableEq, Repr

structure Spec where
  bytes : Nat
  mode : Mode
  deriving DecidableEq, Repr

def fixedWidth : Nat → Option Nat
  | 0x0b => some 1
  | 0x05 => some 2
  | 0x06 => some 4
  | 0x07 => some 8
  | 0x1e => some 16
  | _ => none

/-- Signed and unsigned LEB forms carry their own sign interpretation.
Raw fixed data must have exactly the object width. -/
def integer (spec : Spec) (a : Info.Attribute) : Result Int :=
  match a.form, a.value with
  | 0x0d, .signed n | 0x21, .signed n =>
    if spec.mode = .raw then .error .unsupported else .ok n
  | 0x0f, .unsigned n =>
    if spec.mode = .raw then .error .unsupported else .ok (Int.ofNat n)
  | f, .unsigned n => do
    let some w := fixedWidth f | throw .unsupported
    if n ≥ 256 ^ w then throw .invalid
    if spec.mode = .raw ∧ w ≠ spec.bytes then throw .conflict
    let x := Int.ofNat n
    if spec.mode = .signed ∧ 2 * n ≥ 256 ^ w then return x - Int.ofNat (256 ^ w)
    else return x
  | _, _ => .error .unsupported

def Spec.modulus (spec : Spec) : Nat := 256 ^ spec.bytes

/-- Numeric fit before conversion to an object bit pattern. -/
abbrev Spec.Fits (spec : Spec) (x : Int) : Prop :=
  if spec.mode = .signed then
    -(spec.modulus : Int) ≤ 2 * x ∧ 2 * x < (spec.modulus : Int)
  else 0 ≤ x ∧ x < (spec.modulus : Int)

def Spec.pattern (spec : Spec) (x : Int) : Nat :=
  (if x < 0 then x + (spec.modulus : Int) else x).toNat

/-- No partial block, out-of-range integer or unknown form supplies a complete value. -/
def encode (spec : Spec) (a : Info.Attribute) : Result (List UInt8) :=
  if spec.bytes = 0 ∨ 8 * spec.bytes > Location.maxBits then .error .unsupported
  else if a.name ≠ 0x1c then .error .unsupported
  else if a.form ∈ [0x03, 0x04, 0x09, 0x0a] then
    match a.value with
    | .octets bs =>
      if bs.length = spec.bytes then .ok bs
      else if bs.length < spec.bytes then .error .incomplete else .error .conflict
    | _ => .error .invalid
  else do
    let x ← integer spec a
    if spec.Fits x then return Wire.encode .little spec.bytes (spec.pattern x)
    else throw .conflict

/-- Complete bytes with no physical register or memory allocation. -/
def storage (spec : Spec) (_ : Info.Target) (a : Info.Attribute) : Result Location.Locations :=
  (encode spec a).map fun bs => .single (.whole (.implicit bs))

/-- Complete target bytes, preserving a block or a representable integer. -/
def Encoded (spec : Spec) (a : Info.Attribute) (bs : List UInt8) : Prop :=
  a.name = 0x1c ∧ 0 < spec.bytes ∧ 8 * spec.bytes ≤ Location.maxBits ∧
  bs.length = spec.bytes ∧
  ((a.form ∈ [0x03, 0x04, 0x09, 0x0a] ∧ a.value = .octets bs) ∨
    ∃ x, integer spec a = .ok x ∧ spec.Fits x ∧ Location.littleValue bs = spec.pattern x)

end Constant

/-- Validate one concrete constant using the ordinary PC, identity, value and layout checks.
The independently supplied width must match exactly, even when high bits are zero. -/
def validateConstant (cat : Info.Catalog) (profile : Info.Profile) (tables : LocalTables)
    (id : DieId) (pc : Nat) (spec : Constant.Spec) (m : Location.Machine)
    (truth : Result (Observation Location.Expected)) : Except CheckError Unit := do
  if pc ≠ m.pc then throw (.binding .mismatch)
  let obs ← truth.mapError CheckError.binding
  if obs.value.bits ≠ 8 * spec.bytes then throw (.binding .conflict)
  validateDie cat profile tables (Constant.storage spec) id m none truth

end Silmaril.Dwarf.Bindings
end
