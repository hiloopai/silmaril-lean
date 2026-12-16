module

public import Silmaril.Prelude.ValueFamily.CStruct.Defs
public import Silmaril.Prelude.ValueFamily.FieldLayouts

/-! # C record placement in declaration order -/

@[expose] public section
namespace Silmaril.ValueFamily

variable {Fam : Type _} {A : Type} (abi : A) (F : Fam) [Family.{_,0,0} F]

namespace CStruct

variable [Ordered F] [l : FieldLayouts abi F]

def placement (packed : Bool := false) : CLayout.Layout (Ordered.count F) :=
  CLayout.aggregate .struct packed fun j => (l.atTag (fromFin F j)).layout

def offset (t : Tag F) (packed : Bool := false) : Nat :=
  (placement abi F packed).offset (toFin F t)

variable {packed : Bool}

/-- The default is the ABI named by the carrier. An explicit query must use this ABI. -/
instance : HasLayout (CStruct abi F packed) := ⟨(placement abi F packed).field⟩
instance : HasLayoutIn abi (CStruct abi F packed) := ⟨(placement abi F packed).field⟩

theorem default_eq_selected :
    layoutOf (CStruct abi F packed) = layoutIn abi (CStruct abi F packed) := rfl

end CStruct
end Silmaril.ValueFamily
