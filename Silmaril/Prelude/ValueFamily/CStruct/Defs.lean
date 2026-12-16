module

public import Silmaril.Prelude.ValueFamily.Defs
public import Silmaril.Prelude.LayoutRep.Defs

/-! # A semantic record indexed by its ABI and field family -/

@[expose] public section
namespace Silmaril.ValueFamily

variable {Fam : Type _} {A : Type}

/-- ABI and packing select the interpretation of the fields. No byte image is implied. -/
structure CStruct (abi : A) (F : Fam) [Family.{_,0,0} F] (packed : Bool := false) where
  get : Tuple F

namespace CStruct

variable (abi : A) (F : Fam) [Family.{_,0,0} F] {packed : Bool}

instance : Intersection (CStruct abi F packed) F := ⟨fun t x => x.get t⟩

instance : Product (CStruct abi F packed) F where
  assemble := mk
  project_assemble _ _ := rfl
  assemble_project _ := rfl

/-- Collect a bag of projections, even when the source cannot be reconstructed. -/
def of {T : Type} [Intersection T F] (x : T) (packed : Bool := false) : CStruct abi F packed :=
  ⟨fields F x⟩

@[simp] theorem of_get {T : Type} [Intersection T F] (x : T) (t : Tag F) :
    (of abi F x packed).get t = project F t x := rfl

/-- A lawful product gives a two-sided value isomorphism for either packing policy. -/
@[instance_reducible] def iso (T : Type) [Intersection T F] [p : Product T F]
    (packed : Bool := false) : LayoutIso T (CStruct abi F packed) where
  toFun x := of abi F x packed
  invFun x := p.assemble x.get
  left_inv := p.assemble_project
  right_inv x := congrArg mk (funext (p.project_assemble x.get))

instance (priority := low) (T : Type) [Intersection T F] [Product T F] :
    LayoutIso T (CStruct abi F packed) := iso abi F T packed

end CStruct
end Silmaril.ValueFamily
