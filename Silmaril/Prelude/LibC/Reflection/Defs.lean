module

public import Silmaril.Prelude.LibC.Linux.Defs
public import Silmaril.Prelude.CReflect.Typed
public import Silmaril.Prelude.PointerMeta.Pointer
public import Silmaril.Prelude.PointerMeta.Storage
public import Silmaril.Prelude.PointerMeta.Shape

/-! # Typed fields of selected glibc declarations -/

@[expose] public section
namespace Silmaril.LibC

open ScalarABI (CScalar Target)
open CReflect

/-- A void pointer has no object type on which to ask for storage. -/
inductive Void

abbrev VoidPtr := TypedPtr Void
abbrev CLong := CLayout.Ranked .long Int64

/-- Compute the classification from the declared C ranks, never from their size. -/
abbrev infoOfType (T : Type) [CLayout.HasType T] : HasPointerInfo T :=
  ⟨PointerMeta.ofTy PointerMeta.scalar (CLayout.HasType.ty T)⟩

instance : HasPointerInfo SizeT := infoOfType SizeT
instance : HasPointerInfo SSizeT := infoOfType SSizeT
instance : HasPointerInfo PtrdiffT := infoOfType PtrdiffT
instance : HasPointerInfo IntptrT := infoOfType IntptrT
instance : HasPointerInfo UintptrT := infoOfType UintptrT
instance : HasPointerInfo OffT := infoOfType OffT
instance : HasPointerInfo TimeT := infoOfType TimeT
instance : HasPointerInfo ClockT := infoOfType ClockT
instance : HasPointerInfo SusecondsT := infoOfType SusecondsT
instance : HasPointerInfo PidT := infoOfType PidT
instance : HasPointerInfo UidT := infoOfType UidT
instance : HasPointerInfo GidT := infoOfType GidT
instance : HasPointerInfo ModeT := infoOfType ModeT
instance : HasPointerInfo SocklenT := infoOfType SocklenT
instance : HasPointerInfo NfdsT := infoOfType NfdsT

instance : PointerDecl FilePtr := ⟨some FILE, none⟩

@[c_struct]
structure Msghdr where
  msg_name : VoidPtr
  msg_namelen : SocklenT
  msg_iov : TypedPtr Iovec
  msg_iovlen : SizeT
  msg_control : VoidPtr
  msg_controllen : SizeT
  msg_flags : Int32

@[c_struct]
structure Mmsghdr where
  msg_hdr : Msghdr
  msg_len : UInt32

instance : StructLike Timespec :=
  ⟨.ofFin 2 #v["tv_sec", "tv_nsec"].get [TimeT, CLong].get⟩
instance : StructLike Timeval :=
  ⟨.ofFin 2 #v["tv_sec", "tv_usec"].get [TimeT, SusecondsT].get⟩
instance : StructLike Itimerspec :=
  ⟨.ofFin 2 timerLabels.get (fun _ => Timespec)⟩
instance : StructLike Itimerval :=
  ⟨.ofFin 2 timerLabels.get (fun _ => Timeval)⟩
instance : StructLike Iovec :=
  ⟨.ofFin 2 #v["iov_base", "iov_len"].get [VoidPtr, SizeT].get⟩
instance : StructLike Pollfd :=
  ⟨.ofFin 3 #v["fd", "events", "revents"].get [Int32, Int16, Int16].get⟩

abbrev Sigval.arms : Slots := .ofFin 2 #v["sival_int", "sival_ptr"].get [Int32, VoidPtr].get

instance : HasShape Sigval :=
  ⟨.union Sigval.arms (fun i => .single (Sigval.arms.name i) (Sigval.arms.type i))⟩

namespace Reflection

universe u

/-- Recover a dependent family from the entries in declaration order. -/
abbrev two {P : Fin 2 → Type u} (a : P 0) (b : P 1) : (i : Fin 2) → P i :=
  Fin.cases a (Fin.cases b fun i => Fin.elim0 i)

abbrev three {P : Fin 3 → Type u} (a : P 0) (b : P 1) (c : P 2) : (i : Fin 3) → P i :=
  Fin.cases a (two b c)

section
variable {A : Type} (abi : A) [ABI.Aligned abi CScalar]

-- Derived outer structs may embed the original named libc trees.
instance : ByteStruct.ReflectedField.Matches abi Timespec :=
  ⟨(unlabel_label _ (LayoutTree.HasNames.names Timespec)).symm⟩
instance : ByteStruct.ReflectedField.Matches abi Timeval :=
  ⟨(unlabel_label _ (LayoutTree.HasNames.names Timeval)).symm⟩
instance : ByteStruct.ReflectedField.Matches abi Iovec :=
  ⟨(unlabel_label _ (LayoutTree.HasNames.names Iovec)).symm⟩
instance : ByteStruct.ReflectedField.Matches abi Pollfd :=
  ⟨(unlabel_label _ (LayoutTree.HasNames.names Pollfd)).symm⟩
instance : ByteStruct.ReflectedField.Matches abi Sigval :=
  ⟨(unlabel_label _ (LayoutTree.HasNames.names Sigval)).symm⟩
instance : ByteStruct.ReflectedField.Matches abi Itimerspec :=
  ⟨congrArg (fun node => LayoutTree.Tree.record .struct false 2 (fun _ => node))
    (ByteStruct.ReflectedField.Matches.eq (abi := abi) (U := Timespec))⟩
instance : ByteStruct.ReflectedField.Matches abi Itimerval :=
  ⟨congrArg (fun node => LayoutTree.Tree.record .struct false 2 (fun _ => node))
    (ByteStruct.ReflectedField.Matches.eq (abi := abi) (U := Timeval))⟩

instance : HasBindingIn abi Timespec CScalar :=
  ⟨.record ⟨false, _, rfl, fun _ => rfl⟩⟩
instance : HasBindingIn abi Timeval CScalar :=
  ⟨.record ⟨false, _, rfl, fun _ => rfl⟩⟩
instance : HasBindingIn abi Itimerspec CScalar :=
  ⟨.record ⟨false, _, rfl, fun _ => rfl⟩⟩
instance : HasBindingIn abi Itimerval CScalar :=
  ⟨.record ⟨false, _, rfl, fun _ => rfl⟩⟩
instance : HasBindingIn abi Iovec CScalar :=
  ⟨.record ⟨false, _, rfl, fun _ => rfl⟩⟩
instance : HasBindingIn abi Pollfd CScalar :=
  ⟨.record ⟨false, _, rfl, fun _ => rfl⟩⟩
instance : HasBindingIn abi Sigval CScalar :=
  ⟨.union ⟨⟨false, _, rfl, fun _ => rfl⟩, fun _ => .direct rfl⟩⟩

instance : CTypeLikeIn abi Timespec CScalar where
  providers := two (Provider.explicit abi (T := TimeT)) (Provider.explicit abi (T := CLong))
  agrees := ⟨rfl, by rintro ⟨_ | _ | i, h⟩ <;> first | rfl | contradiction⟩

instance : CTypeLikeIn abi Timeval CScalar where
  providers := two (Provider.explicit abi (T := TimeT)) (Provider.explicit abi (T := SusecondsT))
  agrees := ⟨rfl, by rintro ⟨_ | _ | i, h⟩ <;> first | rfl | contradiction⟩

instance : CTypeLikeIn abi Iovec CScalar where
  providers := two (Provider.explicit abi (T := VoidPtr)) (Provider.explicit abi (T := SizeT))
  agrees := ⟨rfl, by rintro ⟨_ | _ | i, h⟩ <;> first | rfl | contradiction⟩

instance : CTypeLikeIn abi Pollfd CScalar where
  providers := three (Provider.explicit abi (T := Int32))
    (Provider.explicit abi (T := Int16)) (Provider.explicit abi (T := Int16))
  agrees := ⟨rfl, by rintro ⟨_ | _ | _ | i, h⟩ <;> first | rfl | contradiction⟩

instance : CTypeLikeIn abi Itimerspec CScalar where
  providers := fun _ => (Provider.explicit abi (T := Timespec))
  agrees := ⟨rfl, fun _ => rfl⟩

instance : CTypeLikeIn abi Itimerval CScalar where
  providers := fun _ => (Provider.explicit abi (T := Timeval))
  agrees := ⟨rfl, fun _ => rfl⟩

instance : CTypeLikeIn abi Sigval CScalar where
  providers :=
    let arm : (v : Fin 2) → Provider (Sigval.arms.type v) CScalar (.explicit abi) :=
      two (Provider.explicit abi (T := Int32)) (Provider.explicit abi (T := VoidPtr))
    { fields := fun v _ => arm v, variant := fun v => some (arm v) }
  agrees := by
    constructor
    · rintro ⟨_ | _ | i, h⟩ _ <;> first | rfl | contradiction
    · rintro ⟨_ | _ | i, h⟩ <;> first | rfl | contradiction

end

instance : PointerMeta.Children Timespec where
  child _ := two (inferInstance : HasPointerInfo TimeT) (inferInstance : HasPointerInfo CLong)
  policy := .payloads

instance : PointerMeta.Children Timeval where
  child _ := two (inferInstance : HasPointerInfo TimeT) (inferInstance : HasPointerInfo SusecondsT)
  policy := .payloads

instance : PointerMeta.Children Iovec where
  child _ := two (inferInstance : HasPointerInfo VoidPtr) (inferInstance : HasPointerInfo SizeT)
  policy := .payloads

instance : PointerMeta.Children Pollfd where
  child _ := three (inferInstance : HasPointerInfo Int32)
    (inferInstance : HasPointerInfo Int16) (inferInstance : HasPointerInfo Int16)
  policy := .payloads

instance : PointerMeta.Children Itimerspec where
  child _ := fun _ => (inferInstance : HasPointerInfo Timespec)
  policy := .payloads

instance : PointerMeta.Children Itimerval where
  child _ := fun _ => (inferInstance : HasPointerInfo Timeval)
  policy := .payloads

instance : PointerMeta.Children Sigval where
  child v _ :=
    two (P := fun i => HasPointerInfo (Sigval.arms.type i))
      (inferInstance : HasPointerInfo Int32) (inferInstance : HasPointerInfo VoidPtr) v
  policy := .payloads

instance : PointerMeta.ArmInfo Sigval :=
  ⟨fun v => some (PointerMeta.Children.child (T := Sigval) v (0 : Fin 1))⟩

instance : HasBinding Timespec CScalar := HasBindingIn.select Target.x86_64SysV Timespec rfl
instance : HasBinding Timeval CScalar := HasBindingIn.select Target.x86_64SysV Timeval rfl
instance : HasBinding Itimerspec CScalar := HasBindingIn.select Target.x86_64SysV Itimerspec rfl
instance : HasBinding Itimerval CScalar := HasBindingIn.select Target.x86_64SysV Itimerval rfl
instance : HasBinding Iovec CScalar := HasBindingIn.select Target.x86_64SysV Iovec rfl
instance : HasBinding Pollfd CScalar := HasBindingIn.select Target.x86_64SysV Pollfd rfl
instance : HasBinding Sigval CScalar := HasBindingIn.select Target.x86_64SysV Sigval rfl

instance : CTypeLike Timespec CScalar := CTypeLikeIn.select Target.x86_64SysV Timespec rfl
instance : CTypeLike Timeval CScalar := CTypeLikeIn.select Target.x86_64SysV Timeval rfl
instance : CTypeLike Itimerspec CScalar := CTypeLikeIn.select Target.x86_64SysV Itimerspec rfl
instance : CTypeLike Itimerval CScalar := CTypeLikeIn.select Target.x86_64SysV Itimerval rfl
instance : CTypeLike Iovec CScalar := CTypeLikeIn.select Target.x86_64SysV Iovec rfl
instance : CTypeLike Pollfd CScalar := CTypeLikeIn.select Target.x86_64SysV Pollfd rfl
instance : CTypeLike Sigval CScalar := CTypeLikeIn.select Target.x86_64SysV Sigval rfl

end Reflection
end Silmaril.LibC
