module

import Silmaril.Prelude.ByteStruct.Derive

/-! Rejected declarations must leave no partial instance or field API. -/

open Silmaril ScalarABI

/-- error: expected a structure, got 'notARecord' -/
#guard_msgs in
@[bytestruct]
def notARecord : Nat := 1

/-- error: duplicate packed option -/
#guard_msgs in
@[bytestruct packed packed]
structure Twice where
  x : UInt8

/-- error: 'Dependent.elem' depends on an earlier field -/
#guard_msgs in
@[bytestruct]
structure Dependent where
  len : UInt8
  elem : Fin len.toNat

/-- error: 'Unspecified.n' requires Blob.Image ℕ -/
#guard_msgs in
@[bytestruct]
structure Unspecified where
  n : Nat

#check_failure Unspecified.field.n

/-- error: byte structure name 'Collision.layout' already exists -/
#guard_msgs in
@[bytestruct]
structure Collision where
  layout : UInt8

/-- error: 'WrongWidth.v' requires ByteStruct.CWidth Target.x86_64SysV (CLayout.Ranked CScalar.long Int32) -/
#guard_msgs in
@[c_struct]
structure WrongWidth where
  v : CLayout.Ranked .long Int32

#check_failure WrongWidth.instHasType

structure Existing where
  tag : UInt8

instance : Blob.Image Existing := Blob.imageOfBytes fun x => Blob.uint8Bytes x.tag

/-- error: 'Existing' already has a byte image, use a layout wrapper -/
#guard_msgs in
attribute [bytestruct] Existing

structure Typed where
  tag : UInt8

instance : CLayout.HasType Typed := ⟨.leaf .unsignedLongLong⟩

/-- error: 'Typed' already has a CLayout.HasType -/
#guard_msgs in
attribute [c_struct] Typed

example : (CLayout.storage Typed).toPair = (8, 8) := rfl
#check_failure Typed.field.tag

structure Aligned where
  tag : UInt8

instance : ByteStruct.Alignment Target.x86_64SysV Aligned := ⟨8, by decide⟩

/-- error: 'Aligned' already has a ByteStruct.Alignment for Target.x86_64SysV -/
#guard_msgs in
attribute [c_struct] Aligned

#check_failure Aligned.instHasType
#check_failure Aligned.instImage

/-- error: 'Aligned' already has a ByteStruct.Alignment for Target.x86_64SysV -/
#guard_msgs in
attribute [bytestruct packed] Aligned

-- A different profile remains available without replacing the existing alignment.
attribute [bytestruct layout=Target.win64] Aligned

example : (ByteStruct.fieldAt Target.x86_64SysV Aligned).align = 8 := rfl
example : (ByteStruct.fieldAt Target.win64 Aligned).align = 1 := rfl

structure Generic (α : Type) where
  item : α

instance {α : Type} [CLayout.HasType α] : CLayout.HasType (Generic α) :=
  ⟨CLayout.HasType.ty α⟩

/-- error: 'Generic' already has a CLayout.HasType -/
#guard_msgs in
attribute [c_struct] Generic

-- An alignment that becomes applicable only after deriving the byte providers.
structure Conditional (α : Type) where
  tag : α

instance {α : Type} [Blob.Image (Conditional α)] : ByteStruct.Alignment Target.win64 (Conditional α) :=
  ⟨8, by decide⟩

/-- error: 'Conditional' already has a ByteStruct.Alignment for Target.win64 -/
#guard_msgs in
attribute [bytestruct layout=Target.win64] Conditional

#check_failure Conditional.instImage

-- Geometry alone does not install an image or alignment.
structure GeometryOnly where
  value : Float

instance : Blob.Image GeometryOnly := Blob.imageOfBytes fun _ => ByteArray.empty
instance : ByteStruct.Alignment Target.x86_64SysV GeometryOnly := ⟨1, by decide⟩

attribute [c_struct] GeometryOnly

example : GeometryOnly.defaultLayout.size = 8 := rfl
#check_failure GeometryOnly.instAlignment
#check_failure GeometryOnly.instImage

-- Neither attribute replaces a preexisting default.
structure SizedFirst where
  tag : UInt8

instance : HasLayout SizedFirst := ⟨.packed 7⟩

/-- error: 'SizedFirst' already has a HasLayout -/
#guard_msgs in
attribute [c_struct] SizedFirst

/-- error: 'SizedFirst' already has a HasLayout -/
#guard_msgs in
attribute [bytestruct] SizedFirst

#check_failure SizedFirst.instHasType
#check_failure SizedFirst.instImage

/-- error: 'ByteProof.valid' is a proof field -/
#guard_msgs in
@[bytestruct]
structure ByteProof : Type where
  valid : True

/-- error: 'CDependent.item' depends on an earlier field -/
#guard_msgs in
@[c_struct]
structure CDependent where
  count : UInt8
  valid : count ≠ 0
  item : Fin count.toNat

#check_failure CDependent.reflectedFields
#check_failure WrongWidth.reflectedFields

structure Shaped where
  x : UInt8

instance : CReflect.StructLike Shaped := ⟨.single "x" UInt8⟩

/-- error: 'Shaped' already has a CReflect.HasShape -/
#guard_msgs in
attribute [c_struct] Shaped

#check_failure Shaped.field.x
#check_failure Shaped.instHasType

/-- error: duplicate tags option -/
#guard_msgs in
@[c_struct tags=Labels tags=Keys]
structure RepeatedOption where
  code : UInt8

/-- error: tags requires c_struct -/
#guard_msgs in
@[bytestruct tags=Labels]
structure ByteOnly where
  code : UInt8

/-- error: byte structure name 'Clash.FieldTag' already exists -/
#guard_msgs in
@[c_struct]
structure Clash where
  FieldTag : UInt8

#check_failure Clash.field.FieldTag
#check_failure Clash.FieldFamily

attribute [c_struct tags=Keys] Clash
example : Clash.fieldIndex .FieldTag = Clash.field.FieldTag := rfl

/-- error: choose only one c_tag or c_anonymous -/
#guard_msgs in
@[c_struct c_anonymous packed c_tag="conflict"]
structure BothNames where
  key : UInt8

/-- error: empty c_typedef -/
#guard_msgs in
@[c_struct tags=Columns c_typedef=""]
structure EmptyAlias where
  key : UInt8

/-- error: duplicate c_typedef -/
#guard_msgs in
@[c_struct c_typedef="One" c_anonymous c_typedef="Two"]
structure TwoAliases where
  key : UInt8

#check_failure TwoAliases.FieldTag

private structure ExistingNames where
  x : UInt16

private abbrev key : ValueFamily.Descriptor ExistingNames "field" := ⟨⟩
instance (priority := high) : HasCName key := ⟨.struct (.named "old") none⟩

/-- error: 'ExistingNames.FieldFamily' already has a HasCName -/
#guard_msgs in
attribute [c_struct c_tag="new"] ExistingNames

#check_failure ExistingNames.field.x
#check_failure ExistingNames.FieldFamily
#check_failure (inferInstance : HasCName ExistingNames)
example : cNameOf key = .struct (.named "old") none := rfl

instance : HasCName ExistingNames := ⟨.struct .anonymous (some "Existing")⟩

/-- error: 'ExistingNames' already has a HasCName -/
#guard_msgs in
attribute [c_struct c_anonymous] ExistingNames

attribute [c_struct] ExistingNames

example : cNameOf ExistingNames = .struct .anonymous (some "Existing") := rfl
example : cNameOf ExistingNames.FieldFamily = .struct (.named "old") none := rfl
#check_failure (inferInstance : CName.Agrees ExistingNames ExistingNames.FieldFamily)

structure Specialized (T : Type) where
  item : T

instance : HasCName (Specialized UInt16) := ⟨.struct .anonymous none⟩

/-- error: 'Specialized' already has a HasCName -/
#guard_msgs in
attribute [c_struct c_typedef="Alias"] Specialized

#check_failure Specialized.FieldTag
