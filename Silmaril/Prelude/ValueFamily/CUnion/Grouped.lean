module

import Silmaril.Prelude.ValueFamily.CUnion.Reflect
import Silmaril.Prelude.ValueFamily.CUnion.Thms
import Silmaril.Prelude.ValueFamily.Layout
import Silmaril.Prelude.CUnion.Examples

/-! Reuse a generated declaration with a two-field arm and a sparse tag. -/

namespace Silmaril.ValueFamily.CUnion.Grouped

open Silmaril.CUnion.Examples (Cell Number)
open ScalarABI CReflect
private abbrev Addr := Silmaril.CUnion.Examples.Pointer

private abbrev F := Cell.VariantFamily

private def labelAt {Fam : Type} [FamilyClass Fam] [OrderedFamilyClass Fam] [LabelsFamilyClass Fam]
    (key : Fam) (i : Fin (Ordered.count key)) := label? key (fromFin key i)

example : labelAt Cell.VariantFamily (1 : Fin 2) = some "bytes" := rfl

private abbrev host := Target.x86_64SysV
private abbrev guest := Target.i386SysV

example : True := by
  fail_if_success have : HasLayoutIn host (UInt32 × Addr) := inferInstance
  fail_if_success have : StoredTags Number.VariantFamily UInt16 := inferInstance
  fail_if_success have : HasLayout (CUnion host F) := inferInstance
  trivial

variable {A : Type} (abi : A) [ABI.Aligned abi CScalar]

private abbrev bundle := ArmBundle.of abi F Cell trivial
private instance : ArmLayouts abi F := (bundle abi).layouts
private instance : ArmTrees abi F CScalar := (bundle abi).trees
private abbrev U := CUnion abi F
private abbrev T := TaggedUnion abi F UInt16

example : KnownArm (T abi) F := inferInstance
example : LayoutIso Cell (U abi) := inferInstance
example : LayoutIso Cell (T abi) := inferInstance
example (x : Cell) : ((TaggedUnion.iso abi F UInt16 Cell).toFun x).code = Cell.tagValue (Cell.variant x) :=
  rfl
example : CTypeLikeIn abi (U abi) CScalar := inferInstance
example : CTypeLike (T abi) CScalar := inferInstance
example : SlotMap F (shapeOf (T abi)).variants := inferInstance
example : (bundle abi).providers.variant (1 : Fin 2) = none := rfl
example : (bindingOf (U abi)).tag? = none := rfl
example (n : UInt32) (p : Addr) :
    (inject F Cell.VariantTag.bytes (n, p) : T abi).code = 7 := rfl
example : (layoutOf (T host)).toPair = (24, 8) := by decide +kernel
example : (layoutOf (T guest)).toPair = (12, 4) := by decide +kernel
example : layoutOf (T abi) = layoutIn abi Cell := by
  rw [← HasLayoutTree.layout_eq (T := T abi), ← HasLayoutTreeIn.layout_eq (T := Cell)]
  rfl
example : ((bindingOf (T host)).field (1 : Fin 2) (1 : Fin 2)).offset = 16 := by decide +kernel
example : ((bindingOf (T guest)).field (1 : Fin 2) (1 : Fin 2)).offset = 8 := by decide +kernel
example : ((SlotMap.variant? F (bindingOf (U host)) Cell.VariantTag.bytes).map (·.offset)) = some 0 :=
  by decide +kernel

-- Outer packing keeps the interior padding before the pointer in the record arm.
private abbrev Dense := TaggedUnion host F UInt16 true
example : (layoutOf Dense).toPair = (18, 1) := by decide +kernel
example : (layoutOf (TaggedUnion host F UInt16 false true)).toPair = (18, 2) := by decide +kernel
example : ((bindingOf Dense).field (1 : Fin 2) (1 : Fin 2)).offset = 10 := by decide +kernel
example : True := by
  fail_if_success have : HasLayoutIn host (UInt32 × Addr) := inferInstance
  trivial

private abbrev bare := ArmBundle.of abi Number.VariantFamily Number trivial
private instance : ArmLayouts abi Number.VariantFamily := (bare abi).layouts
private instance : ArmTrees abi Number.VariantFamily CScalar := (bare abi).trees

example : LayoutIso Number (CUnion abi Number.VariantFamily) := inferInstance
example : treeOf (CUnion abi Number.VariantFamily) = CReflect.root (treeIn abi Number) :=
  (bare abi).payload_original

end Silmaril.ValueFamily.CUnion.Grouped
