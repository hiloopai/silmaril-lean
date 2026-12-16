module

public import Silmaril.Prelude.CEnum.Thms
public import Silmaril.Prelude.CReflect.Typed

/-! # A stored enumeration has nullary alternatives and one code tree -/

@[expose] public section
namespace Silmaril.CEnum

open CReflect ScalarABI

variable (T : Type) [CEnum T] [o : Ordinal T]

/-- Each stored alternative is identified by a tag and carries no payload. -/
abbrev alternatives : Slots :=
  ⟨o.count, Tag T, o.index, o.tagAt, o.tagAt_index, o.index_tagAt, o.name, fun _ => Unit⟩

variable [CLayout.HasType T] [CLayout.HasType (Code T)]

instance (priority := low) storedShape [Stored T] : HasShape T :=
  ⟨.union (alternatives T) fun _ => .empty⟩

variable [Stored T] {A : Type} (abi : A) [ABI.Aligned abi CScalar]

instance (priority := low) storedBindingIn : HasBindingIn abi T CScalar := ⟨.enum (Code T)⟩
instance (priority := low) storedBinding : HasBinding T CScalar := ⟨.enum (Code T)⟩

omit o in
theorem stored_treeIn : treeIn abi T = treeIn abi (Code T) :=
  congrArg (LayoutTree.resolve abi) (Stored.type_eq (T := T))

omit o in
theorem stored_treeOf : treeOf T = treeOf (Code T) := stored_treeIn T Target.x86_64SysV

instance (priority := low) storedTypeIn : CTypeLikeIn abi T CScalar where
  providers := Provider.explicit (T := Code T) abi
  agrees := congrArg unlabel (stored_treeIn T abi)

instance (priority := low) storedType : CTypeLike T CScalar where
  profile := .default
  providers := Provider.default (T := Code T)
  agrees := congrArg unlabel (stored_treeOf T)

end Silmaril.CEnum
