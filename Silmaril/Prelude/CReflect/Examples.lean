module

import Silmaril.Prelude.CReflect.Thms

/-! # Consumer probes without macros or codecs -/

namespace Silmaril.CReflect.Examples

open ScalarABI (CScalar Target)
open LayoutTree (Tree)
variable {A : Type}

inductive Key where
  | flags | sequence
  deriving DecidableEq

abbrev columns : Slots where
  count := 2
  Index := Key
  toFin | .flags => 0 | .sequence => 1
  fromFin j := if j = 0 then .flags else .sequence
  from_to i := by cases i <;> rfl
  to_from j := by revert j; decide
  name | .flags => "flags" | .sequence => "sequence"
  type | .flags => UInt8 | .sequence => UInt64

structure Header where
  flags : UInt8
  sequence : UInt64

instance : StructLike Header := ⟨columns⟩

abbrev headerNode (abi : A) [ABI.Aligned abi CScalar] (i : Fin 2) : Tree CScalar :=
  .named (columns.name (columns.fromFin i)) (if i = 0 then treeIn abi UInt8 else treeIn abi UInt64)

abbrev headerTree (abi : A) [ABI.Aligned abi CScalar] : Tree CScalar :=
  .named "Header" (.record .struct false 2 (headerNode abi))

instance (abi : A) [ABI.Aligned abi CScalar] : HasLayoutIn abi Header :=
  ⟨(headerTree abi).layout⟩

instance (abi : A) [ABI.Aligned abi CScalar] : HasLayoutTreeIn abi Header CScalar :=
  ⟨headerTree abi, rfl⟩

abbrev headerGroup (abi : A) [ABI.Aligned abi CScalar] :
    Group .struct columns (treeIn abi Header) := ⟨false, headerNode abi, rfl, fun _ => rfl⟩

instance (abi : A) [ABI.Aligned abi CScalar] : HasBindingIn abi Header CScalar :=
  ⟨.record (headerGroup abi)⟩

def columnProviders (abi : A) [ABI.Aligned abi CScalar] : FieldProviders (.explicit abi) CScalar columns
  | .flags => .explicit abi (T := UInt8)
  | .sequence => .explicit abi (T := UInt64)

instance (abi : A) [ABI.Aligned abi CScalar] : CTypeLikeIn abi Header CScalar where
  providers := columnProviders abi
  agrees := ⟨rfl, by intro i; cases i <;> rfl⟩

abbrev sysv := Target.x86_64SysV
instance : HasBinding Header CScalar := HasBindingIn.select sysv Header rfl
instance : CTypeLike Header CScalar := CTypeLikeIn.select sysv Header rfl

example : columns.equivFin .sequence = 1 := rfl
example : (shapeOf Header).variants.type (0 : Fin 1) = Header := rfl
example : ((shapeOf Header).fields (0 : Fin 1)).type Key.sequence = UInt64 := rfl

example (abi : A) [ABI.Aligned abi CScalar] :
    ((bindingIn abi Header).field (0 : Fin 1) Key.sequence).node.layout = layoutIn abi UInt64 :=
  (bindingIn abi Header).field_layout CTypeLikeIn.providers CTypeLikeIn.agrees
    (0 : Fin 1) Key.sequence

example : ((bindingOf Header).field (0 : Fin 1) Key.sequence).offset = 8 := by decide +kernel
example : ((bindingIn Target.i386SysV Header).field (0 : Fin 1) Key.sequence).offset = 4 := by decide +kernel
example : (bindingOf Header).flatten.layout.size = 16 := by decide +kernel

-- Wrong label, width and a different rank of identical geometry.
example : ¬nameFits "flags" (headerNode sysv 1) := by change ¬("sequence" = "flags"); decide
example : ¬(Provider.default (T := UInt8) (ι := CScalar)).matches (treeOf UInt64) := by
  intro h
  have := congrArg OffsetSet.Placement.Field.size h.layout_eq
  exact (by decide : 8 ≠ 1) this
example : ¬(Provider.default (T := Int64) (ι := CScalar)).matches (treeOf UInt64) := by
  intro h
  cases h

-- Replacing the default by a same-width leaf invalidates the record binding.
example : True := by
  let _ : HasLayoutTree Header CScalar := ⟨.leaf .unsignedChar (layoutOf Header), rfl⟩
  fail_if_success have _ : HasBinding Header CScalar := inferInstance
  trivial

-- Direct union members can be nominal types with their own storage.
abbrev casesShape : Shape := .union columns fun v => .single (columns.name v) (columns.type v)
abbrev casesTree : Tree CScalar := .record .union false 2 (headerNode sysv)
abbrev casesArms : Alternatives casesShape casesTree :=
  ⟨⟨false, headerNode sysv, rfl, fun _ => rfl⟩, fun _ => .direct rfl⟩
abbrev casesRefs : ArmProviders (.explicit sysv) CScalar casesShape :=
  ⟨fun v _ => columnProviders sysv v, fun v => some (columnProviders sysv v)⟩
theorem casesAgree : casesArms.agrees casesRefs :=
  ⟨fun v _ => by cases v <;> rfl, fun v => by cases v <;> rfl⟩
example : (casesArms.group.member .sequence).layout = layoutIn sysv UInt64 :=
  casesArms.variant_layout casesAgree .sequence rfl
example : ((Binding.union casesArms).field .sequence 0).offset = 0 := by decide +kernel

-- A packed tag and union. The inner record retains its own natural layout.
abbrev arms : Shape := .union (.single "packet" (UInt8 × UInt64)) (fun _ => columns)
abbrev payload : Tree CScalar :=
  .record .union false 1 fun _ => .named "packet" (treeIn sysv Header)
abbrev packetMembers (j : Fin 2) : Tree CScalar :=
  if j = 0 then .named "tag" (treeIn sysv UInt8) else .named "payload" payload
abbrev packet : Tree CScalar := .record .struct true 2 packetMembers
abbrev outer : Group .struct (envelope UInt8) packet :=
  ⟨true, packetMembers, rfl, by intro j; by_cases h : j = 0 <;> simp [nameFits, packetMembers, h]⟩
abbrev packets : Alternatives arms payload where
  group := ⟨false, fun _ => .named "packet" (treeIn sysv Header), rfl, fun _ => rfl⟩
  products _ := .record (headerGroup sysv)
abbrev tagged : Binding arms packet := .tagged UInt8 outer packets
abbrev packetRefs : tagged.Providers (.explicit sysv) :=
  (Provider.explicit sysv (T := UInt8), { fields := fun _ => columnProviders sysv })

example : tagged.agrees (UInt8 × Header) packetRefs :=
  ⟨rfl, fun _ i => by cases i <;> rfl, fun _ => rfl⟩

example : (tagged.field 0 .sequence).offset = 9 := by decide +kernel
example : (tagged.field 0 .sequence).path = [1,0,1] := rfl
example : (tagged.field 0 .sequence).effective.align = 1 := rfl
example : (tagged.field 0 .sequence).node.layout.align = 8 := rfl
example : (tagged.field 0 .sequence).Fits packet.layout := tagged.field_fits 0 .sequence
example : tagged.tag?.map Projection.offset = some 0 := by decide +kernel
example : (tagged.variant? 0).map Projection.offset = some 1 := by decide +kernel
example : tagged.flatten.layout.size = 17 := by decide +kernel

-- A tag-only declaration has semantic ordinals but no stored payload.
abbrev status : Binding (.union (.single "ok" Unit) fun _ => .empty) (treeOf UInt32) :=
  .enum UInt32
example : status.variant? 0 = none := rfl
example : status.agrees Unit (Provider.default (T := UInt32)) := rfl

-- An empty physical union has no selectable DNF term.
abbrev noArms : Binding (.union .empty Fin.elim0) (.record .union false 0 Fin.elim0 : Tree CScalar) :=
  .union ⟨⟨false, Fin.elim0, rfl, fun i => Fin.elim0 i⟩, fun v => Fin.elim0 v⟩
example : noArms.flatten.layout.size = 0 := by decide +kernel
example (c : noArms.flatten.alternatives.Index) : False := by
  cases c with | any i _ => exact Fin.elim0 i

end Silmaril.CReflect.Examples
