module

public import Init

/-! Standalone Linux v6.18 BTF. IDs are positional, starting at 1. ID 0 is implicit void.
Numeric fields are mathematical naturals unless signed explicitly. Wire ranges are checked
separately. See `docs/projects/bpf/BTF.md` for the metadata profile. -/

@[expose] public section

namespace Silmaril.Machine.BPF.BTF

abbrev Bytes := List UInt8
abbrev TypeId := Nat
abbrev StrOff := Nat

structure Member where
  nameOff : StrOff
  typeId : TypeId
  bitOffset : Nat
  /-- Zero unless this is a bitfield in a composite with kind_flag set. -/
  bitfieldSize : Nat := 0
  deriving Repr, DecidableEq

structure Enumerator where
  nameOff : StrOff
  /-- Unsigned bit pattern in the 32- or 64-bit wire container, even for signed enums. -/
  value : Nat
  deriving Repr, DecidableEq

structure Param where
  nameOff : StrOff
  typeId : TypeId
  deriving Repr, DecidableEq

structure VarInfo where
  typeId : TypeId
  offset : Nat
  size : Nat
  deriving Repr, DecidableEq

/-- Cases in UAPI kind order. Sizes are in bytes. Tag flags distinguish arbitrary attributes. -/
inductive Kind where
  | int (size encoding bitOffset bits : Nat)
  | ptr (target : TypeId)
  | array (elem index : TypeId) (count : Nat)
  | struct_ (size : Nat) (kflag : Bool) (members : List Member)
  | union_ (size : Nat) (kflag : Bool) (members : List Member)
  | enum_ (size : Nat) (signed : Bool) (values : List Enumerator)
  | fwd (isUnion : Bool)
  | typedef (target : TypeId)
  | volatile (target : TypeId)
  | const (target : TypeId)
  | restrict (target : TypeId)
  | func (proto : TypeId) (linkage : Nat)
  | funcProto (ret : TypeId) (params : List Param)
  | var (target : TypeId) (linkage : Nat)
  | dataSec (size : Nat) (vars : List VarInfo)
  | float (size : Nat)
  | declTag (target : TypeId) (componentIdx : Int) (attributeFlag : Bool)
  | typeTag (target : TypeId) (attributeFlag : Bool)
  | enum64 (size : Nat) (signed : Bool) (values : List Enumerator)
  deriving Repr, DecidableEq

structure Node where
  nameOff : StrOff
  kind : Kind
  deriving Repr, DecidableEq

structure Graph where
  types : List Node
  strings : Bytes
  deriving Repr, DecidableEq

def Graph.lookup (g : Graph) : TypeId → Option Node
  | 0 => none
  | i + 1 => g.types[i]?

/-- The suffix at any in-range byte offset through (excluding) the first NUL. -/
def Graph.stringAt (g : Graph) (off : StrOff) : Option Bytes :=
  let tail := g.strings.drop off
  if tail.contains 0 then some (tail.takeWhile (· != 0)) else none

def Kind.modifier? : Kind → Option TypeId
  | .typedef i | .volatile i | .const i | .restrict i | .typeTag i _ => some i
  | _ => none

def Graph.resolveAux (g : Graph) : Nat → TypeId → Option TypeId
  | 0, _ => none
  | _ + 1, 0 => some 0
  | fuel + 1, i + 1 => do
    let t ← g.lookup (i + 1)
    match t.kind.modifier? with
    | some j => g.resolveAux fuel j
    | none => some (i + 1)

/-- Strip qualifiers, type tags and typedefs. Cycles and missing nodes fail. -/
def Graph.resolve (g : Graph) (i : TypeId) : Option TypeId :=
  g.resolveAux (g.types.length + 1) i

def Graph.sizeAux (g : Graph) (ptrBytes : Nat) : Nat → TypeId → Option Nat
  | 0, _ => none
  | fuel + 1, i => do
    let t ← g.lookup i
    match t.kind with
    | .int s .. | .float s | .struct_ s .. | .union_ s .. | .enum_ s .. | .enum64 s .. => some s
    | .ptr _ => some ptrBytes
    | .array elem _ count => return (← g.sizeAux ptrBytes fuel elem) * count
    | other => g.sizeAux ptrBytes fuel (← other.modifier?)

/-- Declared object size. Pointer width comes from the target, never the BTF header. -/
def Graph.sizeOf (g : Graph) (ptrBytes : Nat) (i : TypeId) : Option Nat :=
  g.sizeAux ptrBytes g.types.length i

/-- Values 0 through 12 in Linux v6.18 bpf_core_relo_kind order. -/
inductive CoreKind where
  | fieldByteOffset | fieldByteSize | fieldExists | fieldSigned | fieldLshiftU64 | fieldRshiftU64
  | typeIdLocal | typeIdTarget | typeExists | typeSize | enumvalExists | enumvalValue | typeMatches
  deriving Repr, DecidableEq

structure CoreRelo where
  insnOff : Nat
  typeId : TypeId
  accessStrOff : StrOff
  kind : CoreKind
  deriving Repr, DecidableEq

structure FuncInfo where
  insnOff : Nat
  typeId : TypeId
  deriving Repr, DecidableEq

structure LineInfo where
  insnOff : Nat
  fileNameOff : StrOff
  lineOff : StrOff
  lineCol : Nat
  deriving Repr, DecidableEq

def LineInfo.line (l : LineInfo) : Nat := l.lineCol / 1024
def LineInfo.column (l : LineInfo) : Nat := l.lineCol % 1024

/-- All instruction offsets in these ELF metadata records are in bytes. -/
structure SecInfo (α : Type) where
  secNameOff : StrOff
  records : List α
  deriving Repr, DecidableEq

structure Ext where
  funcs : List (SecInfo FuncInfo)
  lines : List (SecInfo LineInfo)
  relos : List (SecInfo CoreRelo)
  deriving Repr, DecidableEq

end Silmaril.Machine.BPF.BTF
