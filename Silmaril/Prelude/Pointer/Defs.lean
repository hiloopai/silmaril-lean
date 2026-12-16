module

public import Silmaril.Prelude.LayoutTree.Defs
public import Silmaril.Prelude.Niche.Layout

/-! # Pointer declarations, numeric address domains and C slot compatibility -/

@[expose] public section
namespace Silmaril

/-- Metadata for a direct pointer declaration. Either annotation may be unknown. -/
class PointerDecl (P : Type) where
  target? : Option Type
  nullable? : Option Bool

/-- A bounded numeric domain. Zero has an exact partial constructor. -/
class AddressWord (W : Type) where
  width : Nat
  positive : 0 < width
  address : W → Nat
  bound : ∀ x, address x < 2 ^ (8 * width)
  injective : Function.Injective address
  null? : Option W
  null_iff : ∀ x, null? = some x ↔ address x = 0

/-- Designation of an address carrier as a pointer. -/
class Pointer (P : Type) where
  word : AddressWord P

/-- The pointee is a type index independent of its own layout or inhabitants. -/
class PointerTo (P : Type) [Pointer P] where
  Target : Type

namespace Pointer

variable {P : Type}

instance (priority := low) [p : Pointer P] : AddressWord P := p.word

abbrev width (P : Type) [p : Pointer P] : Nat := p.word.width
abbrev address [p : Pointer P] (x : P) : Nat := p.word.address x
abbrev null? (P : Type) [p : Pointer P] : Option P := p.word.null?
def nullable (P : Type) [Pointer P] : Bool := (null? P).isSome

/-- Evidence needed before removing a distinguished null from the numeric domain. -/
class LawfulNull (P : Type) [Pointer P] [Null P] : Prop where
  zero : address (Null.null : P) = 0

end Pointer

@[instance_reducible] def PointerDecl.ofPointer (P : Type) [Pointer P] : PointerDecl P :=
  ⟨none, some (Pointer.nullable P)⟩

@[instance_reducible] def PointerDecl.ofTyped (P : Type) [Pointer P] [PointerTo P] : PointerDecl P :=
  ⟨some (PointerTo.Target P), some (Pointer.nullable P)⟩

instance (priority := low) {P : Type} [Pointer P] [PointerTo P] : PointerDecl P :=
  .ofTyped P

instance (priority := low - 1) {P : Type} [Pointer P] : PointerDecl P := .ofPointer P

/-- A phantom target and one address. This does not carry a referent. -/
structure TypedPtr (T : Type) (Addr : Type := UInt64) where
  raw : Addr

open ScalarABI
variable {A T W : Type}

/-- Both the numeric width and the complete selected geometry fit the C pointer slot. -/
class PointerIn (abi : A) (P : Type) [ABI.Aligned abi CScalar] [Pointer P]
    [HasLayoutIn abi P] : Prop where
  layout_eq : layoutIn abi P = ABI.field abi CScalar.pointer
  width_eq : Pointer.width P = (layoutIn abi P).size

class PointerDefault (P : Type) [Pointer P] [HasLayout P] : Prop where
  layout_eq : layoutOf P = ABI.field Target.x86_64SysV CScalar.pointer
  width_eq : Pointer.width P = (layoutOf P).size

instance (priority := low) {P : Type} [Pointer P] [HasLayoutIn Target.x86_64SysV P]
    [h : PointerIn Target.x86_64SysV P] : PointerDefault P := ⟨h.layout_eq, h.width_eq⟩

instance : AddressWord UInt64 where
  width := 8
  positive := by decide
  address := UInt64.toNat
  bound x := x.toNat_lt
  injective := fun _ _ h => UInt64.toNat_inj.mp h
  null? := some 0
  null_iff x := by simp [← UInt64.toNat_inj, eq_comm]

instance : AddressWord UInt32 where
  width := 4
  positive := by decide
  address := UInt32.toNat
  bound x := x.toNat_lt
  injective := fun _ _ h => UInt32.toNat_inj.mp h
  null? := some 0
  null_iff x := by simp [← UInt32.toNat_inj, eq_comm]

/-- Presence of the exact zero constructor, for producing a total null value. -/
class AddressWord.HasNull (W : Type) [a : AddressWord W] : Prop where
  present : a.null?.isSome

instance : AddressWord.HasNull UInt64 := ⟨rfl⟩
instance : AddressWord.HasNull UInt32 := ⟨rfl⟩

/-- The address domain uses the ABI pointer width, independently of any codec. -/
class PointerWidth (abi : A) [ABI.Aligned abi CScalar] (W : Type) [AddressWord W] : Prop where
  eq : AddressWord.width W = ABI.size abi CScalar.pointer

instance : PointerWidth Target.x86_64SysV UInt64 := ⟨rfl⟩
instance : PointerWidth Target.win64 UInt64 := ⟨rfl⟩
instance : PointerWidth Target.i386SysV UInt32 := ⟨rfl⟩

namespace TypedPtr

instance [DecidableEq W] : DecidableEq (TypedPtr T W) := fun x y =>
  if h : x.raw = y.raw then isTrue (congrArg mk h)
  else isFalse (fun e => h (congrArg raw e))

instance [Repr W] : Repr (TypedPtr T W) := ⟨fun x => reprPrec x.raw⟩

variable [a : AddressWord W]

instance : Pointer (TypedPtr T W) where
  word := {
    width := a.width, positive := a.positive
    address := fun x => a.address x.raw
    bound := fun x => a.bound x.raw
    injective := fun _ _ h => congrArg mk (a.injective h)
    null? := a.null?.map mk
    null_iff := fun ⟨x⟩ => by
      rw [← a.null_iff x]
      cases a.null? <;> simp
  }

instance : PointerTo (TypedPtr T W) := ⟨T⟩

/-- C declaration geometry alone does not certify runtime carrier width. -/
instance : CLayout.HasType (TypedPtr T W) := ⟨.leaf .pointer⟩

instance (abi : A) [ABI.Aligned abi CScalar] [h : PointerWidth abi W] :
    PointerIn abi (TypedPtr T W) := ⟨rfl, h.eq⟩

instance [h : AddressWord.HasNull W] : Null (TypedPtr T W) :=
  ⟨⟨a.null?.get h.present⟩⟩

instance [h : AddressWord.HasNull W] : Pointer.LawfulNull (TypedPtr T W) :=
  ⟨(a.null_iff _).mp (Option.some_get h.present).symm⟩

end TypedPtr

namespace NonNull

variable {P : Type} [p : Pointer P] [Null P] [h : Pointer.LawfulNull P]

instance : Pointer (NonNull P) where
  word := {
    width := p.word.width, positive := p.word.positive
    address := fun x => p.word.address x.value
    bound := fun x => p.word.bound x.value
    injective := fun _ _ e => Restricted.ext (p.word.injective e)
    null? := none
    null_iff := fun x => ⟨(fun e => by cases e), fun e =>
      (x.allowed (p.word.injective (e.trans h.zero.symm))).elim⟩
  }

instance [PointerTo P] : PointerTo (NonNull P) := ⟨PointerTo.Target P⟩

instance (abi : A) [ABI.Aligned abi CScalar] [HasLayoutIn abi P] [k : PointerIn abi P] :
    PointerIn abi (NonNull P) := ⟨k.layout_eq, k.width_eq⟩

instance [HasLayout P] [k : PointerDefault P] : PointerDefault (NonNull P) :=
  ⟨k.layout_eq, k.width_eq⟩

end NonNull
end Silmaril
