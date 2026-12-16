module

public import Silmaril.Prelude.ValueFamily.Defs

/-! # C discriminant vocabularies and finite semantic values, independent of storage -/

@[expose] public section
namespace Silmaril

universe u

/-- A projection and a partial bijection between tags and their integer codes. -/
class CEnum (T : Type u) where
  Tag : Type
  Code : Type
  project : T → Tag
  encode : Tag → Code
  decode : Code → Option Tag
  decode_encode (t : Tag) : decode (encode t) = some t
  encode_decode {c : Code} {t : Tag} : decode c = some t → encode t = c

namespace CEnum

attribute [reducible] Tag Code

variable {T : Type u} [CEnum T]

theorem encode_injective : Function.Injective (encode (T := T)) := by
  intro a b h
  simpa only [decode_encode, Option.some.injEq] using congrArg (decode (T := T)) h

/-- Extract just the integer discriminant. -/
def flatten (x : T) : Code T := encode (project x)

def Valid (T : Type u) [CEnum T] (c : Code T) : Prop := (decode c).isSome

/-- Enumerate the closed tags. A payload source need not inhabit every arm,
and many source values can project to the same tag. -/
class Ordinal (T : Type u) [CEnum T] where
  count : Nat
  tagAt : Fin count → Tag T
  index : Tag T → Fin count
  name : Tag T → String
  tagAt_index (t : Tag T) : tagAt (index t) = t
  index_tagAt (i : Fin count) : index (tagAt i) = i

variable [Ordinal T]

/-- Declaration-order index of the active constructor, discarding payloads. -/
def variant (x : T) : Fin (Ordinal.count T) := Ordinal.index (project x)

/-- The declared integer code can be sparse, signed or out of order. -/
def codeAt (T : Type u) [CEnum T] [Ordinal T] (i : Fin (Ordinal.count T)) : Code T :=
  encode (Ordinal.tagAt i)

def nameAt (T : Type u) [CEnum T] [Ordinal T] (i : Fin (Ordinal.count T)) : String :=
  Ordinal.name (Ordinal.tagAt i)

/-- Unrecognized integers have no closed variant index. -/
def index? (T : Type u) [CEnum T] [Ordinal T] (c : Code T) : Option (Fin (Ordinal.count T)) :=
  (decode c).map Ordinal.index

/-- An exact numeric interpretation. Signed integers keep their sign. -/
class IntegerCode (C : Type) where
  toInt : C → Int
  injective : Function.Injective toInt

instance : IntegerCode Int := ⟨id, fun _ _ h => h⟩
instance : IntegerCode Int8 := ⟨Int8.toInt, fun _ _ h => Int8.toInt_inj.mp h⟩
instance : IntegerCode Int16 := ⟨Int16.toInt, fun _ _ h => Int16.toInt_inj.mp h⟩
instance : IntegerCode Int32 := ⟨Int32.toInt, fun _ _ h => Int32.toInt_inj.mp h⟩
instance : IntegerCode Int64 := ⟨Int64.toInt, fun _ _ h => Int64.toInt_inj.mp h⟩
instance : IntegerCode UInt8 :=
  ⟨fun x => x.toNat, fun _ _ h => UInt8.toNat_inj.mp (Int.ofNat_inj.mp h)⟩
instance : IntegerCode UInt16 :=
  ⟨fun x => x.toNat, fun _ _ h => UInt16.toNat_inj.mp (Int.ofNat_inj.mp h)⟩
instance : IntegerCode UInt32 :=
  ⟨fun x => x.toNat, fun _ _ h => UInt32.toNat_inj.mp (Int.ofNat_inj.mp h)⟩
instance : IntegerCode UInt64 :=
  ⟨fun x => x.toNat, fun _ _ h => UInt64.toNat_inj.mp (Int.ofNat_inj.mp h)⟩

/-- Every closed tag names a unique whole value. The projection of an erased
payload, an alias or an extensible carrier need not satisfy either inverse. -/
class Finite (T : Type) [CEnum T] [Ordinal T] [IntegerCode (Code T)] where
  restore : Tag T → T
  restore_project (x : T) : restore (project x) = x
  project_restore (t : Tag T) : project (restore t) = t

/-- An enum's nominal family key, distinct from the tags used as indices. -/
abbrev Variants (T : Type) : ValueFamily.Descriptor T "enum" := .mk

/-- The semantic integer at a declaration-order ordinal. -/
def intCodeAt (T : Type u) [CEnum T] [Ordinal T] [IntegerCode (Code T)]
    (i : Fin (Ordinal.count T)) : Int :=
  IntegerCode.toInt (codeAt T i)

def intCode [IntegerCode (Code T)] (x : T) : Int := IntegerCode.toInt (flatten x)

/-- Integer codes in constructor declaration order. -/
def declaredCodes (T : Type u) [CEnum T] [Ordinal T] [IntegerCode (Code T)] : List Int :=
  (List.finRange (Ordinal.count T)).map (intCodeAt T)

/-- Canonical enumeration of the code set. Sorting leaves the ordinal table intact. -/
def sortedCodes (T : Type u) [CEnum T] [Ordinal T] [IntegerCode (Code T)] : List Int :=
  (declaredCodes T).mergeSort (fun a b => decide (a ≤ b))

/-- Search by exact integer equality so an out-of-range input never wraps. -/
def indexInt? (T : Type u) [CEnum T] [Ordinal T] [IntegerCode (Code T)]
    (c : Int) : Option (Fin (Ordinal.count T)) :=
  (List.finRange (Ordinal.count T)).find? fun i => decide (intCodeAt T i = c)

variable (S : Type) [CEnum S] [Ordinal S] [IntegerCode (Code S)] [Finite S]

def fromIndex (i : Fin (Ordinal.count S)) : S := Finite.restore (Ordinal.tagAt i)

def decodeInt? (c : Int) : Option S := (indexInt? S c).map (fromIndex S)

end CEnum
end Silmaril
