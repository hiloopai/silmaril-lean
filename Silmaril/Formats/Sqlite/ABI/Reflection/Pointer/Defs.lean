module

public import Silmaril.Formats.Sqlite.ABI.Reflection.Targets.Defs
public import Silmaril.Prelude.Pointer.Defs
public import Silmaril.Prelude.PointerMeta.Storage

/-! # Pointer metadata for SQLite leaves and arrays -/

@[expose] public section
namespace Silmaril.SqliteABI

/-- A pointer's classification is independent of target lookup and of ABI storage. -/
def Atom.info : Atom → PointerMeta.Info
  | .ptr _ | .callback _ => .direct
  | .scalar k => PointerMeta.scalar k

instance (a : Atom) : HasPointerInfo (Object a) := ⟨a.info⟩
instance (a : Alias) : HasPointerInfo (Stable.Typedef a) := ⟨a.atom.info⟩
instance (h : Handle) : HasPointerInfo (Stable.Opaque h) := ⟨.unknown⟩

/-- Classification of the base object only. Allocated flexible tails are outside it. -/
instance (priority := low - 1) (m : Member) : HasPointerInfo (Object m) :=
  ⟨PointerMeta.ofTy Atom.info (m.ty id)⟩

/-- Use the supplied element count only for a flexible member. The caller
must establish the count separately from the base object layout. -/
def Member.payloadInfo (m : Member) (count : Nat) : PointerMeta.Info :=
  match m with
  | .flex a => a.info.array count
  | _ => pointerInfo (Object m)

theorem Member.payloadInfo_zero (m : Member) :
    m.payloadInfo 0 = pointerInfo (Object m) := by cases m <;> rfl

theorem Member.payloadInfo_succ (a : Atom) (n : Nat) :
    (Member.flex a).payloadInfo (n + 1) = a.info.nested := rfl

theorem Member.valueTail_free_iff (n : Nat) :
    (Member.flex Handle.value.pointer).payloadInfo n = .free ↔ n = 0 := by
  cases n <;> simp [payloadInfo, Handle.pointer, Atom.info, PointerMeta.Info.array,
    PointerMeta.Info.nested]

instance (a : Atom) [p : PointerDecl (Object a)] : PointerDecl (Object (Member.atom a)) :=
  ⟨p.target?, p.nullable?⟩

instance (s : String) : PointerDecl (Object (Atom.ptr s)) :=
  ⟨(Atom.ptr s).pointee?.map Pointee.type, none⟩

instance (s : String) : PointerDecl (Object (Atom.callback s)) :=
  ⟨some (FunctionType s), none⟩

instance : PointerDecl (Object (Atom.scalar .pointer)) := ⟨some (ForeignType "void"), none⟩
instance (h : Handle) : PointerDecl (Stable.Pointer h) := ⟨some (Stable.Opaque h), none⟩

/-- Only a pointer typedef can supply a declaration. No runtime nullability is asserted. -/
abbrev Alias.pointerDecl (a : Alias) (_ : a.atom.info = .direct) :
    PointerDecl (Stable.Typedef a) :=
  ⟨a.atom.pointee?.map Pointee.type, none⟩

instance : PointerDecl (Stable.Typedef .filename) := Alias.pointerDecl _ rfl
instance : PointerDecl (Stable.Typedef .callback) := Alias.pointerDecl _ rfl
instance : PointerDecl (Stable.Typedef .syscallPtr) := Alias.pointerDecl _ rfl
instance : PointerDecl (Stable.Typedef .destructorType) := Alias.pointerDecl _ rfl
instance : PointerDecl (Stable.Typedef .fts5ExtensionFunction) := Alias.pointerDecl _ rfl

end Silmaril.SqliteABI
