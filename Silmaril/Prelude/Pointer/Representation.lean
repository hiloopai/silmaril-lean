module

public import Silmaril.Prelude.Pointer.Thms
public import Silmaril.Prelude.Niche.Representation

/-! # Fixed little-endian pointer images for certified x86 slots -/

@[expose] public section
namespace Silmaril
open ScalarABI LayoutRep
variable {A T W : Type}

/-- Tie the numeric address to the parent's existing byte policy. -/
class AddressWord.LittleEndian (W : Type) [AddressWord W] [Blob.Image W] [Blob.Bytes W]
    [Blob.Sized W] : Prop where
  width_eq : Blob.width W = AddressWord.width W
  digits : ∀ x : W, (Blob.bytes x).data.toList =
    KBytes.unpack (AddressWord.width W) (AddressWord.address x)

instance : AddressWord.LittleEndian UInt64 := ⟨rfl, ByteStruct.IntegerLE.bytes_eq⟩
instance : AddressWord.LittleEndian UInt32 := ⟨rfl, ByteStruct.IntegerLE.bytes_eq⟩

instance [Pointer W] [Null W] [Pointer.LawfulNull W] [Blob.Image W] [Blob.Bytes W]
    [Blob.Sized W] [h : AddressWord.LittleEndian W] : AddressWord.LittleEndian (NonNull W) :=
  ⟨h.width_eq, fun x => h.digits x.value⟩

namespace TypedPtr

variable [Blob.Image W] [Blob.Bytes W]

instance : Blob.Image (TypedPtr T W) := Blob.imageOfBytes (Blob.bytes ∘ raw)
instance : Blob.Bytes (TypedPtr T W) := Blob.Bytes.ofFn (Blob.bytes ∘ raw)

instance [Blob.Decoder (ByteStruct.codec W)] : Blob.Decoder (ByteStruct.codec (TypedPtr T W)) where
  decode? b := (ByteStruct.decode? W b).map mk
  roundtrip x := congrArg (Option.map mk) (ByteStruct.decode_bytes x.raw)

variable [Blob.Sized W]

instance : Blob.Sized (TypedPtr T W) := Blob.Sized.ofBytes (Blob.width W) fun x =>
  Blob.bytes_size x.raw

variable [AddressWord W] [le : AddressWord.LittleEndian W]

instance : AddressWord.LittleEndian (TypedPtr T W) := ⟨le.width_eq, fun x => le.digits x.raw⟩

instance (abi : A) [ABI.Aligned abi CScalar] [fit : PointerWidth abi W] :
    ByteStruct.CWidth abi (TypedPtr T W) := ⟨le.width_eq.trans fit.eq⟩

section Profile
variable (abi : Target) [fit : PointerWidth abi W]

instance [ByteStruct.CWidth abi (TypedPtr T W)] : ByteStruct.Alignment abi (TypedPtr T W) :=
  ⟨ABI.alignment abi CScalar.pointer, ABI.alignment_pos abi CScalar.pointer⟩

theorem bytes_size (x : TypedPtr T W) : (Blob.bytes x).size = (layoutIn abi (TypedPtr T W)).size :=
  (Blob.bytes_size x.raw).trans (le.width_eq.trans fit.eq)

instance : HasLayoutRepIn abi (TypedPtr T W) := ⟨.ofBytes _ Blob.bytes (bytes_size abi)⟩
instance : Selector (layoutRepIn abi (TypedPtr T W)) := ⟨Blob.bytes, fun _ => rfl⟩

theorem noPadding : (layoutRepIn abi (TypedPtr T W)).NoPadding :=
  Model.ofBytes_noPadding _ _ (bytes_size abi)

theorem agreement (x : TypedPtr T W) (b : ByteArray) :
    (layoutRepIn abi (TypedPtr T W)).valid x b ↔ Blob.IsImage x.raw (Blob.ofBytes b) :=
  (((Blob.Bytes.spec x.raw).iff_eq _).trans Blob.ofBytes_inj).symm

end Profile

variable [PointerWidth Target.x86_64SysV W]

instance : HasLayoutRep (TypedPtr T W) := ⟨layoutRepIn Target.x86_64SysV (TypedPtr T W)⟩
instance : Selector (layoutRep (TypedPtr T W)) := ⟨Blob.bytes, fun _ => rfl⟩
instance : HasPackedLayout (TypedPtr T W) := .ofDefault (noPadding Target.x86_64SysV)
instance : Selector (HasPackedLayout.model (T := TypedPtr T W)) := ⟨Blob.bytes, fun _ => rfl⟩
instance : IsPacked (TypedPtr T W) := ⟨rfl, fun _ _ => Iff.rfl⟩

end TypedPtr
end Silmaril
