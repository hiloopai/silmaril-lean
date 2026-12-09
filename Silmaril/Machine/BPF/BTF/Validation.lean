module

public import Silmaril.Machine.BPF.BTF.Types
public import Silmaril.Machine.BPF.BTF.Extension

/-! Structural checks for standalone BTF and a target-dependent layout profile.
These are pure metadata checks. See `docs/projects/bpf/BTF.md` for their limits. -/

@[expose] public section

namespace Silmaril.Machine.BPF.BTF

structure Profile where
  /-- Target pointer size, either 4 or 8 bytes. -/
  ptrBytes : Nat
  /-- Permit DATASEC size zero before ELF relocation. Offsets may still be placeholders. -/
  relocatable : Bool := false
  deriving Repr, DecidableEq

def Kind.refs : Kind → List TypeId
  | .ptr i | .typedef i | .volatile i | .const i | .restrict i | .func i _
  | .var i _ | .declTag i .. | .typeTag i _ => [i]
  | .array i j _ => [i, j]
  | .struct_ _ _ ms | .union_ _ _ ms => ms.map Member.typeId
  | .funcProto i ps => i :: ps.map Param.typeId
  | .dataSec _ vs => vs.map VarInfo.typeId
  | .int .. | .enum_ .. | .fwd .. | .float .. | .enum64 .. => []

def Node.names (n : Node) : List StrOff :=
  n.nameOff :: match n.kind with
    | .struct_ _ _ ms | .union_ _ _ ms => ms.map Member.nameOff
    | .enum_ _ _ vs | .enum64 _ _ vs => vs.map Enumerator.nameOff
    | .funcProto _ ps => ps.map Param.nameOff
    | _ => []

def Graph.named (g : Graph) (off : StrOff) : Bool :=
  (g.stringAt off).any fun s => !s.isEmpty

def Graph.namesValid (g : Graph) (n : Node) : Bool :=
  n.names.all (fun off => (g.stringAt off).isSome) &&
  match n.kind with
  | .ptr .. | .array .. | .volatile .. | .const .. | .restrict .. | .funcProto .. =>
    n.nameOff == 0
  | .fwd .. | .typedef .. | .func .. | .var .. | .dataSec .. | .declTag .. | .typeTag .. =>
    g.named n.nameOff
  | .enum_ _ _ vs | .enum64 _ _ vs => vs.all fun v => g.named v.nameOff
  | _ => true

def Graph.refsValid (g : Graph) (n : Node) : Bool :=
  n.kind.refs.all fun i => i == 0 || (g.lookup i).isSome

def Graph.kindAt (g : Graph) (i : TypeId) : Option Kind := (g.lookup i).map Node.kind

def Graph.baseKind (g : Graph) (i : TypeId) : Option Kind :=
  (g.resolve i).bind g.kindAt

/-- Edges needed for a finite object representation. Pointer targets are deliberately absent. -/
def Graph.dependencies (g : Graph) (i : TypeId) : List TypeId :=
  match g.kindAt i with
  | some (.array elem ..) => [elem]
  | some (.struct_ _ _ ms) | some (.union_ _ _ ms) => ms.map Member.typeId
  | some k => k.modifier?.toList
  | none => []

def Graph.ids (g : Graph) : List TypeId := (List.range g.types.length).map Nat.succ

/-- Repeatedly remove vertices with no outstanding dependencies. -/
def Graph.peel (g : Graph) : Nat → List TypeId → List TypeId
  | 0, todo => todo
  | n + 1, todo =>
    let rest := todo.filter fun i => (g.dependencies i).any todo.contains
    if rest.length == todo.length then todo else g.peel n rest

def Graph.finiteLayout (g : Graph) : Bool := (g.peel g.types.length g.ids).isEmpty

def Kind.regularInt : Kind → Bool
  | .int s _ off bits => off == 0 && bits == 8 * s && [1,2,4,8,16].contains s
  | _ => false

/-- Half-open bit interval of one member, including legacy INT offsets. -/
structure Span where
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq

def Graph.memberSpan (g : Graph) (ptrBytes : Nat) (kflag : Bool) (m : Member) :
    Option Span := do
  let base ← g.baseKind m.typeId
  let capacity := 8 * (← g.sizeOf ptrBytes m.typeId)
  guard (m.fits kflag)
  if let .int _ _ off bits := base then
    if !kflag then
      return ⟨m.bitOffset + off, m.bitOffset + off + bits⟩
    guard base.regularInt
  if m.bitfieldSize != 0 then
    match base with
    | .int .. | .enum_ .. | .enum64 .. =>
      guard (m.bitfieldSize ≤ capacity)
      return ⟨m.bitOffset, m.bitOffset + m.bitfieldSize⟩
    | _ => none
  else
    -- Legacy enum members can occupy a full 32-bit bitfield.
    let legacyEnum := !kflag && capacity == 32 && (match base with
      | .enum_ .. => true
      | _ => false)
    guard (legacyEnum || m.bitOffset % 8 == 0)
    return ⟨m.bitOffset, m.bitOffset + capacity⟩

def ordered : Nat → List Span → Bool
  | _, [] => true
  | prev, s :: ss => prev ≤ s.start && ordered s.stop ss

def Graph.compositeValid (g : Graph) (ptrBytes size : Nat) (isUnion flag : Bool)
    (ms : List Member) : Bool :=
  let spans := ms.map (g.memberSpan ptrBytes flag)
  spans.all (fun opt => opt.any (fun s => s.stop ≤ 8 * size)) &&
  if isUnion then ms.all (fun m => m.bitOffset == 0)
  else ordered 0 (spans.filterMap id)

/-- Real types include void, incomplete types and function prototypes. -/
def Graph.typeTarget (g : Graph) (i : TypeId) : Bool :=
  match g.resolve i with
  | none => false
  | some 0 => true
  | some j => match g.kindAt j with
    | none | some (.func ..) | some (.var ..) | some (.dataSec ..) | some (.declTag ..) => false
    | some _ => true

def Graph.paramsValid (g : Graph) (ptrBytes : Nat) : List Param → Bool
  | [] => true
  | p :: ps =>
    if p.typeId == 0 then ps.isEmpty && p.nameOff == 0
    else (g.sizeOf ptrBytes p.typeId).isSome && g.paramsValid ptrBytes ps

def Graph.tagValid (g : Graph) (i : TypeId) (idx : Int) : Bool :=
  let within := fun (n : Nat) => idx == -1 || (0 ≤ idx && idx < (n : Int))
  match g.kindAt i with
  | some (.var ..) | some (.typedef ..) => idx == -1
  | some (.struct_ _ _ ms) | some (.union_ _ _ ms) => within ms.length
  | some (.func proto _) => match g.kindAt proto with
    | some (.funcProto _ ps) => within ps.length
    | _ => false
  | _ => false

def Graph.dataValid (g : Graph) (p : Profile) (size : Nat) (vs : List VarInfo) : Bool :=
  let unresolved := size == 0 && p.relocatable
  (size != 0 || unresolved) &&
  (unresolved || ordered 0 (vs.map fun v => ⟨v.offset, v.offset + v.size⟩)) &&
  vs.all fun v => match g.kindAt v.typeId with
    | some (.var i _) =>
      (unresolved || v.offset + v.size ≤ size) &&
      (g.sizeOf p.ptrBytes i).any (· ≤ v.size)
    | _ => false

def Graph.layoutValid (g : Graph) (p : Profile) : Kind → Bool
  | .int s e off b => [0,1,2,4].contains e && s ≤ 16 && 0 < b && off + b ≤ 128 && off + b ≤ 8 * s
  | .ptr i | .typedef i | .volatile i | .const i | .restrict i | .typeTag i _ => g.typeTarget i
  | .array i j n =>
    (g.baseKind j).any Kind.regularInt &&
    (g.sizeOf p.ptrBytes i).any (fun s => n * s < 0x100000000)
  | .struct_ s f ms => g.compositeValid p.ptrBytes s false f ms
  | .union_ s f ms => g.compositeValid p.ptrBytes s true f ms
  | .enum_ s .. | .enum64 s .. => [1,2,4,8].contains s
  | .fwd _ => true
  | .func i l => l ≤ 2 && (match g.kindAt i with | some (.funcProto ..) => true | _ => false)
  | .funcProto i ps =>
    (g.resolve i == some 0 || (g.sizeOf p.ptrBytes i).isSome) && g.paramsValid p.ptrBytes ps
  | .var i l => l ≤ 2 && (g.sizeOf p.ptrBytes i).isSome
  | .dataSec s vs => g.dataValid p s vs
  | .float s => [2,4,8,12,16].contains s
  | .declTag i idx _ => g.tagValid i idx

def Graph.valid (g : Graph) (p : Profile) : Bool :=
  (p.ptrBytes == 4 || p.ptrBytes == 8) && g.wireFits &&
  g.types.length ≤ 0xfffff && g.strings.length ≤ 0x1000000 &&
  g.strings.head? == some 0 && g.strings.getLast? == some 0 &&
  g.finiteLayout &&
  g.types.all (fun n => g.namesValid n && g.refsValid n && g.layoutValid p n.kind)

def sectionsValid {α : Type} (g : Graph) (ok : α → Bool) (ss : List (SecInfo α)) : Bool :=
  ss.all fun s => g.named s.secNameOff && s.records.all ok

def Graph.funcValid (g : Graph) (f : FuncInfo) : Bool :=
  f.insnOff % 8 == 0 && (match g.kindAt f.typeId with | some (.func ..) => true | _ => false)

def Graph.lineValid (g : Graph) (l : LineInfo) : Bool :=
  l.insnOff % 8 == 0 && (g.stringAt l.fileNameOff).isSome && (g.stringAt l.lineOff).isSome

def Graph.reloValid (g : Graph) (r : CoreRelo) : Bool :=
  r.insnOff % 8 == 0 && (g.lookup r.typeId).isSome && g.named r.accessStrOff

/-- Requires a separately validated companion graph. Access paths are interpreted by CO-RE. -/
def Ext.valid (x : Ext) (g : Graph) : Bool :=
  x.wireFits && sectionsValid g g.funcValid x.funcs && sectionsValid g g.lineValid x.lines &&
  sectionsValid g g.reloValid x.relos

def parse (p : Profile) (bs : Bytes) : Option (Endian × Graph) := do
  let (e, g) ← decode bs
  guard (g.valid p)
  return (e, g)

def parseExt (e : Endian) (g : Graph) (bs : Bytes) : Option Ext := do
  let (order, x) ← decodeExt bs
  guard (order == e && x.valid g)
  return x

end Silmaril.Machine.BPF.BTF
