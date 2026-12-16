module

public import Silmaril.Prelude.PointerMeta.Full
public import Silmaril.Prelude.PointerMeta.Paths

/-! # Automatic proofs and rejected declarations -/

@[expose] public section
namespace Silmaril.PointerMeta.Examples

open CReflect ScalarABI

structure Opaque where
  id : Nat

structure Callback where

instance : PointerDecl Callback := ⟨none, none⟩

example : pointerInfo Callback = .direct := rfl
example : pointerInfo (TypedPtr (TypedPtr Opaque)) = .direct := rfl
example : pointerInfo (Vector Callback 5) = .indirect := rfl
example : PointerFree (Vector Callback 0) := inferInstance
example : PointerFree (Vector Opaque 0) := inferInstance
example : pointerInfo (Vector Opaque 1) = .unknown := rfl
example : pointerInfo (Callback × Opaque) = .indirect := by decide +kernel

/-- The table captures the selected child evidence at instance search time. -/
structure Cell (U : Type) where
  value : U

instance (U : Type) : StructLike (Cell U) := ⟨.single "value" U⟩
instance (U : Type) [c : Child U] : Children (Cell U) :=
  ⟨fun _ _ => c.evidence, .payloads⟩

example : PointerFree (Cell (Cell UInt32)) := inferInstance
example : PointerFree (Cell (Cell UInt32)) := pointerFree _
example : pointerInfo (Cell Opaque) = .unknown := by decide +kernel
example : (pointerFree? (Cell Opaque)).isNone := by decide +kernel
example : True := by
  fail_if_success have _ : PointerFree (Cell Opaque) := inferInstance
  fail_if_success have _ : HasPointerInfo Opaque := inferInstance
  trivial

instance (U : Type) [CLayout.HasType U] : CLayout.HasType (Cell U) :=
  ⟨.record .struct false 1 fun _ => CLayout.HasType.ty U⟩

section Profiles

variable {A : Type} (abi : A) [ABI.Aligned abi CScalar]
variable (U : Type) [CLayout.HasType U]

theorem resolve_name (ty : CLayout.Ty CScalar) (s : String) :
    nameFits s (LayoutTree.resolve abi ty) := by cases ty <;> trivial

theorem resolve_member (ty : CLayout.Ty CScalar) :
    unlabel (child (LayoutTree.resolve abi ty)) = unlabel (LayoutTree.resolve abi ty) := by
  cases ty <;> rfl

instance : HasBindingIn abi (Cell U) CScalar where
  binding := .record ⟨false, fun _ => treeIn abi U, rfl, fun _ => resolve_name abi _ _⟩

instance : CTypeLikeIn abi (Cell U) CScalar where
  providers := fun _ => .explicit abi
  agrees := ⟨rfl, fun _ => resolve_member abi _⟩

instance : HasBinding (Cell U) CScalar := HasBindingIn.select Target.x86_64SysV _ rfl
instance : CTypeLike (Cell U) CScalar := CTypeLikeIn.select Target.x86_64SysV _ rfl

example : Full (Cell UInt32) CScalar := inferInstance
example : FullIn abi (Cell (Cell (TypedPtr Opaque))) CScalar := inferInstance

end Profiles

/-- One pointer arm and one by-value, single-pointer record arm. -/
inductive Choice where
  | callback (p : Callback)
  | cell (r : Cell Callback)

abbrev arg (v : Fin 2) := if v = 0 then Callback else Cell Callback

instance : HasShape Choice := ⟨.union (.ofFin 2 ["callback", "cell"].get arg)
  fun v => .single "arg" (arg v)⟩

instance : Children Choice where
  child v _ := by
    change HasPointerInfo (arg v)
    unfold arg
    split <;> infer_instance
  policy := .payloads

instance : ArmInfo Choice := ⟨fun v => Children.child (T := Choice) v (0 : Fin 1)⟩

example : (directPaths Choice).map (Path.ordinal Choice) = [(0, 0)] := by decide +kernel
example : (indirectPaths Choice).map (Path.ordinal Choice) = [(1, 0)] := by decide +kernel
example : (eitherPaths Choice).map (Path.ordinal Choice) = [(0, 0), (1, 0)] := by decide +kernel
example : (classifiedPaths Choice).map (fun (x, kind) => (x.ordinal Choice, kind)) =
    [((0, 0), .direct), ((1, 0), .indirect)] := by decide +kernel
example : (eitherPaths Choice).Nodup := paths_nodup Choice _
example : pointerInfo Choice = .indirect := by decide +kernel

instance : CLayout.HasType Callback := ⟨.leaf .pointer⟩

instance (v : Fin 2) : CLayout.HasType (arg v) := by
  unfold arg
  split <;> infer_instance

instance : CLayout.HasType Choice :=
  ⟨.record .union false 2 fun v => CLayout.HasType.ty (arg v)⟩

section UnionProfiles

variable {A : Type} (abi : A) [ABI.Aligned abi CScalar]

instance : HasBindingIn abi Choice CScalar where
  binding := .union {
    group := ⟨false, fun j => treeIn abi (arg j), rfl, fun _ => resolve_name abi _ _⟩
    products _ := .direct rfl }

def provider (j : Fin 2) : Provider (arg j) CScalar (.explicit abi) := .explicit abi

instance : CTypeLikeIn abi Choice CScalar where
  providers := ⟨fun v _ => provider abi v, fun v => some (provider abi v)⟩
  agrees := ⟨fun _ _ => resolve_member abi _, fun _ => resolve_member abi _⟩

example : FullIn abi Choice CScalar := inferInstance

-- A bad table can agree at the root and still misclassify the pointer arm.
section WrongArm

local instance : Children Choice := ⟨fun _ _ => ⟨.indirect⟩, .payloads⟩

example : pointerInfo Choice = .indirect := by decide +kernel
example : ¬FullIn Target.x86_64SysV Choice CScalar := by decide +kernel

end WrongArm
end UnionProfiles

-- The same source fields need not occupy any storage in a tag-only representation.
section Erasure

local instance : Children Choice := { (inferInstance : Children Choice) with
  policy := .tagOnly .free }

example : eitherPaths Choice = [] := rfl
example : PointerFree Choice := inferInstance

end Erasure

section Override

local instance : Overrides (Cell Opaque) := ⟨fun _ _ => .direct, fun _ _ => .inl rfl⟩

example : pointerInfo (Cell Opaque) = .indirect := by decide +kernel
example : ¬Info.Refines .direct .free := by simp [Info.Refines]

end Override

section Conflict

-- Matching the number of fields cannot hide a discrepancy with the chosen provider.
local instance : Children (Cell UInt32) := ⟨fun _ _ => ⟨.direct⟩, .payloads⟩

example : True := by
  fail_if_success have _ : Full (Cell UInt32) CScalar := inferInstance
  trivial

example : ¬Full (Cell UInt32) CScalar := by decide +kernel

end Conflict

section WrongPolicy

local instance : Children (Cell UInt32) := ⟨fun _ _ => ⟨.free⟩, .tagOnly .free⟩

example : PointerFree (Cell UInt32) := inferInstance
example : ¬Full (Cell UInt32) CScalar := by decide +kernel

end WrongPolicy

end Silmaril.PointerMeta.Examples
