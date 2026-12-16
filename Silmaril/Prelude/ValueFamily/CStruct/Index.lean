module

public import Silmaril.Prelude.ValueFamily.CStruct.Defs
public import Silmaril.Prelude.ValueFamily.Index

/-! # Ordinal indexing for records with a common field type -/

@[expose] public section
namespace Silmaril.ValueFamily.CStruct

variable {Fam : Type _} {A α : Type} {abi : A} {F : Fam} [Family.{_,0,0} F]
  [Ordered F] [Uniform F α] {packed : Bool}

/-- The carrier specifies the family. Index in declaration order for either packing policy. -/
instance : GetElem (CStruct abi F packed) Nat α (fun _ i => i < Ordered.count F) :=
  fieldGetElem F

theorem getElem_eq_get (x : CStruct abi F packed) (i : Nat) (h : i < Ordered.count F) :
    HEq (x[i]'h) (x.get (fromFin F ⟨i, h⟩)) := getElem_fieldView F x i h

end Silmaril.ValueFamily.CStruct
