module

public import Silmaril.Prelude.Blob.Bytemuck.Defs
public import Silmaril.Prelude.ByteStruct.Defs
public import Silmaril.Prelude.LayoutTree.Named.Defs

/-! Finite C array declarations. Element geometry is resolved under the enclosing ABI. -/

@[expose] public section
namespace Silmaril.ByteStruct

variable {n : Nat} {T : Type}

instance : CLayout.HasType (Blob.FixedBytes n) := ⟨.array (.leaf .unsignedChar) n⟩
instance [CLayout.HasType T] : CLayout.HasType (Vector T n) := ⟨.array (CLayout.HasType.ty T) n⟩
instance [LayoutTree.HasNames T] : LayoutTree.HasNames (Vector T n) :=
  ⟨LayoutTree.HasNames.names T⟩

instance (abi : ScalarABI.Target) : CWidth abi (Blob.FixedBytes n) where
  width_eq := (Nat.one_mul n).symm

instance {A : Type} (abi : A) [ABI.Aligned abi ScalarABI.CScalar]
    [CLayout.HasType T] [Blob.Image T] [Blob.Sized T] [h : CWidth abi T] :
    CWidth abi (Vector T n) where
  width_eq := (Nat.mul_comm n (Blob.width T)).trans (congrArg (· * n) h.width_eq)

end Silmaril.ByteStruct
