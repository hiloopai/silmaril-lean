module

public import Silmaril.Prelude.PointerMeta.Defs
public import Silmaril.Prelude.LayoutTree.Defs
public import Init.Data.Vector.Basic

/-! # Stored C schemas and common by-value carriers -/

@[expose] public section
namespace Silmaril.PointerMeta

open ScalarABI

/-- The scalar vocabulary is closed. Future ranks must select a classification. -/
def scalar : CScalar → Info
  | .pointer => .direct
  | .char | .signedChar | .unsignedChar | .short | .unsignedShort
  | .int | .unsignedInt | .long | .unsignedLong | .longLong | .unsignedLongLong
  | .float | .double => .free

/-- Classify the leaf IDs of a schema without inspecting sizes or following pointers. -/
def ofTy {ι : Type} (atom : ι → Info) : CLayout.Ty ι → Info
  | .leaf k => atom k
  | .array elem n => (ofTy atom elem).array n
  | .record _ _ _ members => (Fields.mk fun i => ofTy atom (members i)).summary

def ofTree {ι : Type} (atom : ι → Info) (t : LayoutTree.Tree ι) : Info := ofTy atom t.ty

instance (rank : CScalar) (T : Type) : HasPointerInfo (CLayout.Ranked rank T) := ⟨scalar rank⟩

instance : HasPointerInfo Unit := ⟨.free⟩
instance : HasPointerInfo Bool := ⟨.free⟩
instance : HasPointerInfo Char := ⟨.free⟩
instance : HasPointerInfo UInt8 := ⟨.free⟩
instance : HasPointerInfo UInt16 := ⟨.free⟩
instance : HasPointerInfo UInt32 := ⟨.free⟩
instance : HasPointerInfo UInt64 := ⟨.free⟩
instance : HasPointerInfo Int8 := ⟨.free⟩
instance : HasPointerInfo Int16 := ⟨.free⟩
instance : HasPointerInfo Int32 := ⟨.free⟩
instance : HasPointerInfo Int64 := ⟨.free⟩
instance : HasPointerInfo Float32 := ⟨.free⟩
instance : HasPointerInfo Float := ⟨.free⟩
instance (n : Nat) : HasPointerInfo (BitVec n) := ⟨.free⟩

instance (T : Type) (n : Nat) [c : Child T] : HasPointerInfo (Vector T n) :=
  ⟨c.evidence.info.array n⟩

instance (T U : Type) [a : Child T] [b : Child U] : HasPointerInfo (T × U) :=
  ⟨(Fields.mk [a.evidence.info, b.evidence.info].get).summary⟩

end Silmaril.PointerMeta
