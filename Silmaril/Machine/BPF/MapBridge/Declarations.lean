module

public import Silmaril.Machine.BPF.BTF.Defs
public import Silmaril.Machine.BPF.Maps.Defs

/-! Resolved LP64 BTF map members and uninitialized ELF map sections.
See `docs/projects/bpf/MapBridge.md` for the relocation boundary. -/

@[expose] public section

namespace Silmaril.Machine.BPF.MapBridge

open Maps

def ascii (g : BTF.Graph) (off : Nat) : Option String := do
  let bs ← g.stringAt off
  guard (!bs.isEmpty && bs.all (· < 128))
  return String.ofList (bs.map fun b => Char.ofNat b.toNat)

/-- Checked narrowing of graph indices, array bounds and resolved byte sizes. -/
def word32 (n : Nat) : Option UInt32 :=
  if n < 2^32 then some n.toUInt32 else none

/-- Preserve the actual pointee ID even when size resolution follows a typedef. -/
def typedShape (g : BTF.Graph) (id : Nat) : Option Btf.Shape := do
  let .ptr t ← g.kindAt id | none
  return Btf.typed (← word32 t) (← word32 (← g.sizeOf 8 t))

def scalarShape (g : BTF.Graph) (id : Nat) : Option Btf.Shape := do
  match ← g.baseKind id with
  | .ptr t =>
    let .array e _ n ← g.kindAt t | none
    let element ← g.kindAt e
    return .ptr (.array (← word32 n) (if element.regularInt then .int else .other))
  | .enum_ _ _ [v] => return Btf.ulong (Int64.ofInt (BTF.signed32 v.value)).toUInt64
  | .enum64 _ _ [v] => return Btf.ulong v.value.toUInt64
  | _ => none

def valuesShape (g : BTF.Graph) (id : Nat) : Option Btf.Shape := do
  let .array t _ 0 ← g.kindAt id | none
  let .ptr target ← g.baseKind t | none
  let base ← g.resolve target
  match ← g.kindAt base with
  | .struct_ .. => return Btf.values (← word32 base)
  | .funcProto .. => return .array 0 (.ptr .funcProto)
  | _ => none

def member (g : BTF.Graph) (m : BTF.Member) : Option Btf.Member := do
  guard (m.bitfieldSize == 0 && m.bitOffset % 8 == 0)
  let name ← ascii g m.nameOff
  let shape ← match name with
    | "key" | "value" => typedShape g m.typeId
    | "values" => valuesShape g m.typeId
    | _ => scalarShape g m.typeId
  return ⟨name, shape⟩

def members (g : BTF.Graph) (id : Nat) : Option (List Btf.Member) := do
  let .struct_ _ _ ms ← g.baseKind id | none
  ms.mapM (member g)

def parseStruct (g : BTF.Graph) (id : Nat) : Option Btf.MapDecl := do
  Btf.parse (fun i => members g i.toNat) (← members g id)

structure Binding where
  name : String
  varId : Nat
  offset : Nat
  size : Nat
  decl : Btf.MapDecl
  deriving DecidableEq, Repr

/-- Offsets in the supplied .maps section, taken from ELF symbols when
DATASEC size is still zero. The caller checks section identity and relocations. -/
abbrev Symbols := String → Option Nat

def relocate (g : BTF.Graph) (symbols : Symbols) (v : BTF.VarInfo) : Option BTF.VarInfo := do
  let node ← g.lookup v.typeId
  let off ← symbols (← ascii g node.nameOff)
  return { v with offset := off }

def binding (g : BTF.Graph) (v : BTF.VarInfo) : Option Binding := do
  let node ← g.lookup v.typeId
  let .var target 1 := node.kind | none
  guard (g.sizeOf 8 target == some v.size)
  let name ← ascii g node.nameOff
  let decl ← parseStruct g target
  return ⟨name, v.typeId, v.offset, v.size, decl⟩

def mapsSection (g : BTF.Graph) : Option (Nat × List BTF.VarInfo) :=
  match g.types.filterMap fun node =>
    match node.kind with
    | .dataSec size vs =>
      if ascii g node.nameOff == some ".maps" then some (size, vs) else none
    | _ => none with
  | [sec] => some sec
  | _ => none

/-- Check the graph, section contents and resolved extents before interpreting
the declarations. Reject nonzero initializers and ambiguous symbol names. -/
def fromGraph (g : BTF.Graph) (data : Bytes) (symbols : Symbols) : Option (List Binding) := do
  guard (g.valid ⟨8, true⟩ && data.all (· == 0))
  let (size, vs) ← mapsSection g
  guard (size == 0 || size == data.length)
  let vars ← if size == 0 then vs.mapM (relocate g symbols) else some vs
  guard (g.dataValid ⟨8, false⟩ data.length vars)
  let maps ← vars.mapM (binding g)
  guard (maps.map Binding.name).Nodup
  return maps

def fromSections (btf data : Bytes) (symbols : Symbols) : Option (List Binding) := do
  let (.le, g) ← BTF.decode btf | none
  fromGraph g data symbols

end Silmaril.Machine.BPF.MapBridge
