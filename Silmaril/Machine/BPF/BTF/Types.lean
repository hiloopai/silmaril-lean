module

public import Silmaril.Machine.BPF.BTF.Wire

/-! Linux v6.18 btf_type and kind-dependent trailing records. -/

@[expose] public section

namespace Silmaril.Machine.BPF.BTF
open Wire

def Member.words (m : Member) : Words :=
  [m.nameOff, m.typeId, m.bitOffset + 0x1000000 * m.bitfieldSize]

def Member.fits (kflag : Bool) (m : Member) : Bool :=
  if kflag then m.bitOffset < 0x1000000 && m.bitfieldSize < 256 else m.bitfieldSize == 0

def readMember (kflag : Bool) : Reader Nat Member
  | n :: i :: off :: xs =>
    let m := if kflag then Member.mk n i (off % 0x1000000) (off / 0x1000000)
      else Member.mk n i off 0
    some (m, xs)
  | _ => none

def Enumerator.words (wide : Bool) (v : Enumerator) : Words :=
  if wide then [v.nameOff, v.value % 0x100000000, v.value / 0x100000000]
  else [v.nameOff, v.value]

def readEnumerator : Bool → Reader Nat Enumerator
  | false, n :: lo :: xs => some (⟨n, lo⟩, xs)
  | true, n :: lo :: hi :: xs => some (⟨n, lo + 0x100000000 * hi⟩, xs)
  | _, _ => none

def Param.words (p : Param) : Words := [p.nameOff, p.typeId]

def readParam : Reader Nat Param
  | n :: i :: xs => some (⟨n, i⟩, xs)
  | _ => none

def VarInfo.words (v : VarInfo) : Words := [v.typeId, v.offset, v.size]

def readVarInfo : Reader Nat VarInfo
  | i :: o :: s :: xs => some (⟨i, o, s⟩, xs)
  | _ => none

structure Frame where
  code : Nat
  flag : Bool
  vlen : Nat
  sizeOrType : Nat
  extra : Words

def Frame.info (f : Frame) : Nat :=
  (if f.flag then 0x80000000 else 0) + 0x1000000 * f.code + f.vlen

def Kind.frame : Kind → Frame
  | .int s e o b => ⟨1, false, 0, s, [0x1000000 * e + 0x10000 * o + b]⟩
  | .ptr i => ⟨2, false, 0, i, []⟩
  | .array i j len => ⟨3, false, 0, 0, [i, j, len]⟩
  | .struct_ s f ms => ⟨4, f, ms.length, s, ms.flatMap Member.words⟩
  | .union_ s f ms => ⟨5, f, ms.length, s, ms.flatMap Member.words⟩
  | .enum_ s f vs => ⟨6, f, vs.length, s, vs.flatMap (Enumerator.words false)⟩
  | .fwd f => ⟨7, f, 0, 0, []⟩
  | .typedef i => ⟨8, false, 0, i, []⟩
  | .volatile i => ⟨9, false, 0, i, []⟩
  | .const i => ⟨10, false, 0, i, []⟩
  | .restrict i => ⟨11, false, 0, i, []⟩
  | .func i l => ⟨12, false, l, i, []⟩
  | .funcProto i ps => ⟨13, false, ps.length, i, ps.flatMap Param.words⟩
  | .var i l => ⟨14, false, 0, i, [l]⟩
  | .dataSec s vs => ⟨15, false, vs.length, s, vs.flatMap VarInfo.words⟩
  | .float s => ⟨16, false, 0, s, []⟩
  | .declTag i idx f => ⟨17, f, 0, i, [(idx % 0x100000000).toNat]⟩
  | .typeTag i f => ⟨18, f, 0, i, []⟩
  | .enum64 s f vs => ⟨19, f, vs.length, s, vs.flatMap (Enumerator.words true)⟩

def Kind.packedFits : Kind → Bool
  | .int _ e o b => e < 16 && o < 256 && b < 256
  | .struct_ _ f ms | .union_ _ f ms => ms.all (Member.fits f)
  | .declTag _ idx _ => -0x80000000 ≤ idx && idx < 0x80000000
  | _ => true

def Node.words (t : Node) : Words :=
  let f := t.kind.frame
  t.nameOff :: f.info :: f.sizeOrType :: f.extra

def Node.fits (t : Node) : Bool := t.kind.frame.vlen < 0x10000 && t.kind.packedFits

def signed32 (w : Nat) : Int :=
  if w < 0x80000000 then (w : Int) else (w : Int) - 0x100000000

def readKind (code : Nat) (flag : Bool) (v x : Nat) (ws : Words) : Option (Kind × Words) := do
  match code with
  | 1 =>
    let d :: tail := ws | none
    guard (d < 0x10000000 && d % 0x10000 < 256)
    return (.int x (d / 0x1000000) (d / 0x10000 % 256) (d % 256), tail)
  | 2 => return (.ptr x, ws)
  | 3 =>
    let i :: j :: len :: tail := ws | none
    return (.array i j len, tail)
  | 4 | 5 =>
    let (ms, tail) ← readMany (readMember flag) v ws
    return ((if code == 4 then .struct_ x flag ms else .union_ x flag ms), tail)
  | 6 | 19 =>
    let (vs, tail) ← readMany (readEnumerator (code == 19)) v ws
    return ((if code == 6 then .enum_ x flag vs else .enum64 x flag vs), tail)
  | 7 => return (.fwd flag, ws)
  | 8 => return (.typedef x, ws)
  | 9 => return (.volatile x, ws)
  | 10 => return (.const x, ws)
  | 11 => return (.restrict x, ws)
  | 12 => return (.func x v, ws)
  | 13 =>
    let (ps, tail) ← readMany readParam v ws
    return (.funcProto x ps, tail)
  | 14 =>
    let l :: tail := ws | none
    return (.var x l, tail)
  | 15 =>
    let (vs, tail) ← readMany readVarInfo v ws
    return (.dataSec x vs, tail)
  | 16 => return (.float x, ws)
  | 17 =>
    let idx :: tail := ws | none
    return (.declTag x (signed32 idx) flag, tail)
  | 18 => return (.typeTag x flag, ws)
  | _ => none

/-- Reconstruct the two header words to reject reserved bits and nonzero unused fields. -/
def readNode : Reader Nat Node
  | n :: info :: x :: ws => do
    let (k, tail) ← readKind (info / 0x1000000 % 32) (info ≥ 0x80000000) (info % 0x10000) x ws
    guard (k.frame.info == info && k.frame.sizeOrType == x)
    return (⟨n, k⟩, tail)
  | _ => none

def Graph.typeWords (g : Graph) : Words := g.types.flatMap Node.words

def Graph.header (g : Graph) : Words :=
  let len := g.typeWords.length * 4
  [24, 0, len, len, g.strings.length]

/-- Syntactic representability, independent of graph references and target layout. -/
def Graph.wireFits (g : Graph) : Bool :=
  g.types.all Node.fits && wordsFit g.typeWords && wordsFit g.header

def encode (e : Endian) (g : Graph) : Option Bytes := do
  guard g.wireFits
  return preamble e ++ putWords e g.header ++ putWords e g.typeWords ++ g.strings

/-- Contiguous type and string sections, with a 24-byte v1 header and exact end of input. -/
def decode (bs : Bytes) : Option (Endian × Graph) := do
  let (e, rest) ← getPreamble bs
  let ([24, 0, len, off, strLen], body) ← readMany (getWord e) 5 rest | none
  guard (len == off && len % 4 == 0)
  let (ws, strings) ← readMany (getWord e) (len / 4) body
  guard (strLen == strings.length)
  let types ← readAll readNode ws.length ws
  return (e, ⟨types, strings⟩)

end Silmaril.Machine.BPF.BTF
