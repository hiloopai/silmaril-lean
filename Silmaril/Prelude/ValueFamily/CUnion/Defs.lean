module

public import Silmaril.Prelude.ValueFamily.Defs
public import Silmaril.Prelude.LayoutRep.Defs

/-! # Lossless values for untagged and tagged C union declarations -/

@[expose] public section
namespace Silmaril.ValueFamily

universe k
variable {Fam : Type k} {A : Type}

/-- The constructor remembers the logical choice. The C payload has no discriminant. -/
structure CUnion (abi : A) (F : Fam) [Family.{k,0,0} F] (packed : Bool := false) where
  tag : Tag F
  value : El F tag

/-- The stored discriminant is computed from the payload's tag, never supplied independently.
Packing of the outer record and of the payload are separate choices. -/
structure TaggedUnion (abi : A) (F : Fam) (Code : Type) [Family.{k,0,0} F]
    (packed : Bool := false) (payloadPacked : Bool := false) where
  payload : CUnion abi F payloadPacked

variable (abi : A) (F : Fam) [Family.{k,0,0} F] {packed payloadPacked : Bool}

namespace CUnion

instance : Union (CUnion abi F packed) F := ⟨mk⟩
instance : GetTag (CUnion abi F packed) F := ⟨tag⟩
instance : Variant (CUnion abi F packed) F := ⟨value⟩
instance : Coproduct (CUnion abi F packed) F := ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- Copy the dependent payload. The source need not have constructors. -/
def of {T : Type} [GetTag T F] [Variant T F] (x : T) (packed := false) : CUnion abi F packed :=
  pack F (unpack F x)

/-- Value equivalence only. The source may have completely different storage. -/
@[instance_reducible] def iso (T : Type) [Union T F] [GetTag T F] [Variant T F] [Coproduct T F]
    (packed := false) : LayoutIso T (CUnion abi F packed) where
  toFun x := of abi F x packed
  invFun x := inject F x.tag x.value
  left_inv x := Coproduct.inject_unpack (F := F) x
  right_inv x := congrArg (pack F) (Coproduct.unpack_inject (T := T) x.tag x.value)

instance (priority := low) (T : Type) [Union T F] [GetTag T F] [Variant T F] [Coproduct T F] :
    LayoutIso T (CUnion abi F packed) := iso abi F T packed

end CUnion

namespace TaggedUnion

variable (Code : Type)

instance : Union (TaggedUnion abi F Code packed payloadPacked) F := ⟨fun t a => ⟨⟨t, a⟩⟩⟩
instance : GetTag (TaggedUnion abi F Code packed payloadPacked) F := ⟨fun x => x.payload.tag⟩
instance : Variant (TaggedUnion abi F Code packed payloadPacked) F := ⟨fun x => x.payload.value⟩
instance : Coproduct (TaggedUnion abi F Code packed payloadPacked) F :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

/-- Retain the logical choice even when the source cannot reconstruct values. -/
def of {T : Type} [GetTag T F] [Variant T F] (x : T)
    (packed := false) (payloadPacked := false) : TaggedUnion abi F Code packed payloadPacked :=
  ⟨CUnion.of abi F x payloadPacked⟩

@[instance_reducible] def iso (T : Type) [Union T F] [GetTag T F] [Variant T F] [Coproduct T F]
    (packed := false) (payloadPacked := false) : LayoutIso T (TaggedUnion abi F Code packed payloadPacked) where
  toFun x := of abi F Code x packed payloadPacked
  invFun x := inject F x.payload.tag x.payload.value
  left_inv x := Coproduct.inject_unpack (F := F) x
  right_inv x := congrArg (pack F) (Coproduct.unpack_inject (T := T) x.payload.tag x.payload.value)

instance (priority := low) (T : Type) [Union T F] [GetTag T F] [Variant T F] [Coproduct T F] :
    LayoutIso T (TaggedUnion abi F Code packed payloadPacked) := iso abi F Code T packed payloadPacked

end TaggedUnion
end Silmaril.ValueFamily
