module

import Silmaril.Prelude.CEnum.Diagnostics
import Silmaril.Prelude.CEnum.Examples
import Silmaril.Prelude.CEnum.Finite.Tests
import Silmaril.Prelude.CEnum.Reflection.Pointer
import Silmaril.Prelude.CEnum.Derive
import Silmaril.Prelude.CUnion.Derive

/-! Imported enum instances, stored geometry, erased pointers and independent union storage. -/

namespace Silmaril.CEnum.Tests

open CReflect Examples ScalarABI

example : nameAt Diagnostics.Exported (0 : Fin 2) = "item" := rfl
example : PointerMeta.Full Diagnostics.Exported.Tag CScalar := inferInstance
#check_failure Diagnostics.Conflict.Tag
#check_failure Diagnostics.Clash.instCEnum
#check_failure Diagnostics.Clash.Kind.a
#check_failure Diagnostics.Clash.variantLabels
#check_failure FiniteTests.Status.VariantTag.again
#check_failure FiniteTests.Compact.Kind.retry

def isItem : Diagnostics.Exported.Tag.VariantTag → Bool
  | Diagnostics.Exported.Tag.VariantTag.item => true
  | .empty => false

example : isItem .item = true := rfl
example : ValueFamily.UniqueLabels Diagnostics.Exported.Tag.VariantFamily :=
  Diagnostics.Exported.Tag.variantLabels.2
example : ValueFamily.KnownArm Wide Wide.VariantFamily := inferInstance
example : ValueFamily.SlotMap Step.Tag.VariantFamily (shapeOf Step.Tag).variants := inferInstance
example : ValueFamily.SlotMap (Variants (Closed (Step Empty)))
    (shapeOf (Closed (Step Empty))).variants := inferInstance
example : ValueFamily.SlotMap.index Step.Tag.VariantFamily (shapeOf Step.Tag).variants
    Step.Tag.done = Step.Tag.done := rfl

example : (shapeOf Step.Tag).variants.Index = Step.Tag := rfl
example : (shapeOf Step.Tag).variants.type Step.Tag.row = Unit := rfl
example : (shapeOf Step.Tag).variants.toFin Step.Tag.done = (1 : Fin 2) := rfl
example : (shapeOf Step.Tag).variants.name Step.Tag.done = "done" := rfl
example : ((shapeOf Step.Tag).fields Step.Tag.row).count = 0 := rfl
example : (shapeOf (Closed (Step Empty))).variants.fromFin (0 : Fin 2) = Step.Tag.row := rfl

example : CTypeLike Wide CScalar := inferInstance
example {A : Type} (abi : A) [ABI.Aligned abi CScalar] :
    CTypeLikeIn abi (Closed Wide) CScalar := inferInstance
example : (layoutOf Wide).toPair = (8, 8) := rfl
example : (layoutIn Target.i386SysV Wide).toPair = (8, 4) := rfl
example : treeIn Target.i386SysV Wide = treeIn Target.i386SysV UInt64 :=
  stored_treeIn Wide _

-- Keep the entire ordinal table abstract. Instance search cannot iterate
-- through the alternatives to establish agreement.
example [Ordinal Wide] : PointerMeta.Full Wide CScalar := inferInstance
example [Ordinal Wide] {A : Type} (abi : A) [ABI.Aligned abi CScalar] :
    PointerMeta.FullIn abi (Closed Wide) CScalar := inferInstance

section
-- An unrelated default tree cannot reuse the code tree certificate.
local instance : HasLayout Wide := ⟨layoutOf UInt8⟩
local instance : HasLayoutTree Wide CScalar := ⟨treeOf UInt8, HasLayoutTree.layout_eq⟩
#check_failure (inferInstance : CTypeLike Wide CScalar)
example : CTypeLikeIn Target.i386SysV Wide CScalar := inferInstance
end

abbrev Row := Step (TypedPtr UInt8)

example : pointerInfo (TypedPtr UInt8) = .direct := rfl
example (p : TypedPtr UInt8) : Arm Row Step.Tag.row := ⟨.row p, rfl⟩
example (p : TypedPtr UInt8) : (split (Step.row p)).2.val = Step.row p := rfl
example : PointerMeta.Full Step.Tag CScalar :=
  PointerMeta.Full.ofAgrees _ _ (PointerMeta.Full.agrees Step.Tag CScalar)
example {A : Type} (abi : A) [ABI.Aligned abi CScalar] :
    PointerMeta.FullIn abi (Closed Row) CScalar :=
  PointerMeta.FullIn.ofAgrees abi _ _ (PointerMeta.FullIn.agrees abi (Closed Row) CScalar)
example : PointerFree Step.Tag := PointerFree.ofFree _ (PointerFree.free Step.Tag)
example : (pointerFree? Step.Tag).isSome = true := rfl
example : PointerFree (Closed Row) := inferInstance
example : PointerMeta.ArmInfo.evidence? (T := Step.Tag) Step.Tag.row = none := rfl
example : PointerMeta.eitherPaths (Closed Row) = [] := stored_paths _ _
example : PointerMeta.either (Closed Row) Step.Tag.row = [] := rfl
#check_failure (inferInstance : HasShape Row)
#check_failure (inferInstance : HasPointerInfo Row)

section
-- A conflicting code classification cannot use the integer's certificate.
local instance : HasPointerInfo Int32 := ⟨.unknown⟩
example : pointerInfo Step.Tag = .unknown := rfl
example : (pointerFree? Step.Tag).isNone = true := rfl
#check_failure (inferInstance : PointerMeta.Full Step.Tag CScalar)
#check_failure (inferInstance : PointerMeta.FullIn Target.i386SysV (Closed Row) CScalar)
end

-- An open word or a combination of flags need not name any constructor.
example : PointerFree (Open Row) := inferInstance
example : PointerFree (CFlags.Set OpenFlag) := inferInstance
example : index? OpenFlag createDb.toInt = none := rfl
#check_failure (inferInstance : HasShape (Open Row))
#check_failure (inferInstance : HasShape (CFlags.Set OpenFlag))

-- A custom decoder with no code metadata cannot establish pointer freedom.
inductive CodeWord where | ok
instance : CLayout.HasType CodeWord := ⟨.leaf .unsignedInt⟩
instance : CEnum CodeWord :=
  ⟨CodeWord, CodeWord, id, id, some, fun _ => rfl, fun h => (Option.some.inj h).symm⟩
instance : Ordinal CodeWord :=
  ⟨1, fun _ => .ok, fun _ => 0, fun _ => "ok", by rintro ⟨⟩; rfl, by decide⟩

example : PointerMeta.unknownPaths (Closed CodeWord) = [] := stored_paths _ _
example : pointerInfo (Closed CodeWord) = .unknown := rfl
#check_failure (inferInstance : PointerFree (Closed CodeWord))
#check_failure (inferInstance : PointerMeta.Full (Closed CodeWord) CScalar)
example : ¬PointerFree (Closed CodeWord) := by decide
example : pointerInfo (Open CodeWord) = .unknown := rfl

section
-- Even an override matching the unsigned integer tree must pass the
-- independent check against the declared code type.
open PointerMeta
local instance : Children (Closed CodeWord) :=
  ⟨fun _ i => Fin.elim0 i, treePolicy (bindingOf (Closed CodeWord)) CTypeLike.providers⟩
example : PointerFree (Closed CodeWord) := inferInstance
example : policyOf (bindingOf (Closed CodeWord)) CTypeLike.providers = .tagOnly .unknown := rfl
#check_failure (inferInstance : Full (Closed CodeWord) CScalar)
example : ¬Full (Closed CodeWord) CScalar := by decide +kernel
example {A : Type} (abi : A) [ABI.Aligned abi CScalar] :
    ¬FullIn abi (Closed CodeWord) CScalar := of_decide_eq_false rfl
end

-- The union stores both a discriminant and a payload. Its geometry and
-- variant function belong to c_union. c_enum supplies the projection.
@[c_enum UInt16 (buffer = 31, count = 7), c_union tagged UInt16 [31, 7]]
inductive Cell where
  | buffer (ptr : TypedPtr (TypedPtr UInt8))
  | count (n : UInt32)

example : ValueFamily.Coproduct Cell.Tag Cell.Tag.VariantFamily := inferInstance
#check_failure (inferInstance : Finite Cell)

example (x : Cell) : variant x = Cell.variant x := by cases x <;> rfl
example (x : Cell) : flatten x = Cell.tagValue (Cell.variant x) := by cases x <;> rfl
example : (layoutOf Cell).size = 16 := rfl
example : (layoutOf Cell.Tag).size = 2 := rfl
example : PointerFree Cell.Tag := inferInstance
example {A : Type} (abi : A) [ABI.Aligned abi CScalar] :
    PointerMeta.FullIn abi Cell.Tag CScalar := inferInstance
#check_failure (inferInstance : PointerFree Cell)
#check_failure (inferInstance : Stored Cell)

end Silmaril.CEnum.Tests
