module

public import Silmaril.Prelude.CUnion.Examples
public import Silmaril.Prelude.CReflect.Projection
public import Silmaril.Prelude.PointerMeta.Full
import Silmaril.Prelude.CUnion.Derive
import Silmaril.Prelude.CReflect.Thms

/-! Clients of the runtime header, with no union representation import. -/

@[expose] public section
namespace Silmaril.CUnion.Reflection.Examples
open Silmaril.CUnion.Examples CReflect ScalarABI

example : (shapeOf Cell).variants.count = 2 := rfl
example : (shapeOf Cell).variants.type (1 : Fin 2) = (UInt32 × CUnion.Examples.Pointer) := rfl
example : ((shapeOf Cell).fields (0 : Fin 2)).name (0 : Fin 1) = "number" := rfl
example (n : UInt32) (p : CUnion.Examples.Pointer) :
    (Cell.reflectedFields 1).get (n, p) (1 : Fin 2) = p := rfl

theorem bytes_iff (x : Cell) (n : UInt32) (p : CUnion.Examples.Pointer) :
    Cell.reflectedArms.get? 1 x = some (n, p) ↔ Cell.bytes n p = x :=
  Cell.reflectedArms.get?_eq_some_iff 1 x (n, p)

example (x : Number) : Cell.reflectedArms.get? 1 (.numeric x) = none := rfl
example : (shapeOf Qualified.Message).variants.name (2 : Fin 3) = "«a.b»" := rfl
example : ((shapeOf Binders).fields (3 : Fin 4)).name (1 : Fin 4) = "field1_2" := rfl
example : ((shapeOf Binders).fields (3 : Fin 4)).type (1 : Fin 4) = UInt16 := rfl
example : (shapeOf Event).variants.type (0 : Fin 2) = Unit := rfl
example : ((shapeOf Event).fields (0 : Fin 2)).count = 0 := rfl
example : Event.reflectedArms.put 0 () = .endOfStream := rfl
#check_failure Cell.unionFrame
#check_failure Cell.arms

example : CTypeLike Cell CScalar := inferInstance
example {A : Type} (abi : A) [ABI.Aligned abi CScalar] : CTypeLikeIn abi Cell CScalar :=
  inferInstance

theorem cell_field_fits {A : Type} (abi : A) [ABI.Aligned abi CScalar]
    (v : (shapeOf Cell).variants.Index) (i : ((shapeOf Cell).fields v).Index) :
    ((bindingIn abi Cell).field v i).Fits (layoutIn abi Cell) := by
  rw [← HasLayoutTreeIn.layout_eq (abi := abi) (T := Cell)]
  exact (bindingIn abi Cell).field_fits v i

example : ((bindingOf Cell).field (1 : Fin 2) (1 : Fin 2)).path = [1, 1, 1] := rfl
example : ((bindingOf Cell).field (1 : Fin 2) (1 : Fin 2)).offset = 16 := by decide +kernel
example : ((bindingIn Target.i386SysV Cell).field (1 : Fin 2) (1 : Fin 2)).offset = 8 :=
  by decide +kernel
example : ((bindingOf Cell).tag?.map (·.offset)) = some 0 := by decide +kernel
example : (bindingOf Number).tag? = none := rfl
example : CTypeLike.profile (T := Event) = .explicit Target.i386SysV := rfl

-- Two semantic arms. Selecting numeric still leaves an independent choice inside Number.
example : (bindingOf Cell).flatten.layout = layoutOf Cell := HasLayoutTree.layout_eq (T := Cell)
example : ((treeOf Cell).select? (fun p => if p = [1,0] then 1 else 0)).map
    (fun s => s.fields.map (·.id)) = some [.unsignedShort, .double] := by decide +kernel

@[c_struct packed]
structure Token where
  flags : UInt8
  id : UInt32

@[c_union]
private inductive Data where
  | token (item : Token)
  | pointer (item : TypedPtr UInt8)
  | nested (cell : Cell)

example : CTypeLike Data CScalar := inferInstance
example : ((bindingOf Data).field (0 : Fin 3) (0 : Fin 1)).node.layout.toPair = (5, 1) :=
  by decide +kernel
example : ((treeOf Data).leafAt? [0,1]).map (·.offset) = some 1 := by decide +kernel
example : (PointerMeta.fields Data (1 : Fin 3)).direct = [(0 : Fin 1)] := rfl
example : (PointerMeta.fields Data (2 : Fin 3)).indirect = [(0 : Fin 1)] := rfl
example : pointerInfo Data = .indirect := rfl
example : (PointerMeta.eitherPaths Data).map (PointerMeta.Path.ordinal Data) = [(1,0), (2,0)] :=
  rfl
example : (PointerMeta.directPaths Cell).map (PointerMeta.Path.ordinal Cell) = [(1,1)] := rfl
example (v : (shapeOf Cell).variants.Index) : PointerMeta.nominal? Cell v = none := rfl
example : PointerMeta.NominalFree Cell := fun _ => rfl
example : PointerFree Number := inferInstance
example : ¬ PointerFree Cell := by decide +kernel
example : (PointerMeta.fields Cell (1 : Fin 2)).either = [(1 : Fin 2)] := rfl
example : (PointerMeta.fields Event (0 : Fin 2)).summary = .free := rfl
example : PointerMeta.Full Cell CScalar := inferInstance
example {A : Type} (abi : A) [ABI.Aligned abi CScalar] :
    PointerMeta.FullIn abi Cell CScalar := inferInstance

@[c_union tagged UInt16 (absent = 0, item = 9)]
private inductive Entry where
  | absent
  | item (sequenceNo : UInt32) (value : Data)

example : PointerMeta.Full Entry CScalar := inferInstance
example {A : Type} (abi : A) [ABI.Aligned abi CScalar] :
    PointerMeta.FullIn abi Entry CScalar := inferInstance
example : PointerMeta.indirect Entry (1 : Fin 2) = [(1 : Fin 2)] := rfl
example : PointerMeta.FullIn Target.i386SysV Entry CScalar := inferInstance

-- C pointer geometry in a 32-bit profile cannot certify a 64-bit address.
example : CTypeLikeIn Target.i386SysV Data CScalar := inferInstance
example : True := by
  fail_if_success have : PointerIn Target.i386SysV (TypedPtr UInt8) := inferInstance
  trivial

@[c_union]
inductive EmptyArms where | first | second

example : PointerFree EmptyArms := inferInstance
example : PointerMeta.Full EmptyArms CScalar := inferInstance
example : (layoutOf EmptyArms).toPair = (0, 1) := by decide +kernel

section

local instance : CLayout.HasType Unit := ⟨.record .struct false 0 Fin.elim0⟩

@[c_union tagged UInt8 [0,1]]
private inductive Choice where
  | absent
  | present (item : Unit)

example : ((shapeOf Choice).fields (0 : Fin 2)).count = 0 := rfl
example : ((shapeOf Choice).fields (1 : Fin 2)).count = 1 := rfl
example : Choice.reflectedArms.put 0 () ≠ Choice.reflectedArms.put 1 () := by
  intro h
  cases h
example : PointerFree Choice := inferInstance
example : PointerMeta.Full Choice CScalar := inferInstance
example : True := by
  let _ : HasPointerInfo UInt8 := ⟨.unknown⟩
  have : pointerInfo Choice = .unknown := rfl
  fail_if_success have : PointerFree Choice := inferInstance
  fail_if_success have : PointerMeta.Full Choice CScalar := inferInstance
  trivial

end

structure Callback where
  symbol : String

instance : CLayout.HasType Callback := ⟨.leaf .pointer⟩

@[c_union tagged UInt8 (custom = 5, absent = 0)]
inductive Hook where
  | absent
  | custom (f : Callback)

example : pointerInfo Hook = .unknown := rfl
example : (PointerMeta.fields Hook (1 : Fin 2)).unknown = [(0 : Fin 1)] := rfl
example : True := by
  fail_if_success have : PointerFree Hook := inferInstance
  fail_if_success have : PointerMeta.Full Hook CScalar := inferInstance
  trivial

instance : PointerDecl Callback := ⟨none, none⟩

example : pointerInfo Hook = .indirect := rfl
example : (PointerMeta.variants Hook).either = [(1 : Fin 2)] := rfl
example : PointerMeta.Full Hook CScalar := inferInstance

example : True := by
  let _ : HasPointerInfo Hook := ⟨.free⟩
  fail_if_success have : PointerMeta.Full Hook CScalar := inferInstance
  trivial

structure Custom where
  x : UInt8

instance : CLayout.HasType Custom := ⟨.leaf .unsignedChar⟩
instance {A : Type} (abi : A) [ABI.Aligned abi CScalar] : HasLayoutTreeIn abi Custom CScalar :=
  ⟨.leaf .signedChar (layoutIn abi Custom), rfl⟩

@[c_union]
inductive Mixed where
  | custom (x : Custom)
  | ptr (x : TypedPtr UInt8)

example : (shapeOf Mixed).variants.count = 2 := rfl
example : HasBinding Mixed CScalar := inferInstance
example : pointerInfo Mixed = .indirect := rfl
example : (PointerMeta.variants Mixed).unknown = [(0 : Fin 2)] := rfl
example : True := by
  fail_if_success have : CTypeLike Mixed CScalar := inferInstance
  fail_if_success have : CTypeLikeIn Target.x86_64SysV Mixed CScalar := inferInstance
  trivial

end Silmaril.CUnion.Reflection.Examples
