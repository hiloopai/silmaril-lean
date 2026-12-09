module

public import Silmaril.Machine.BPF.BTF.Wire

/-! Linux v6.18 .BTF.ext with exact known record sizes and contiguous subsections. -/

@[expose] public section

namespace Silmaril.Machine.BPF.BTF
open Wire

def CoreKind.code : CoreKind → Nat
  | .fieldByteOffset => 0
  | .fieldByteSize => 1
  | .fieldExists => 2
  | .fieldSigned => 3
  | .fieldLshiftU64 => 4
  | .fieldRshiftU64 => 5
  | .typeIdLocal => 6
  | .typeIdTarget => 7
  | .typeExists => 8
  | .typeSize => 9
  | .enumvalExists => 10
  | .enumvalValue => 11
  | .typeMatches => 12

def CoreKind.ofCode (n : Nat) : Option CoreKind :=
  ([.fieldByteOffset, .fieldByteSize, .fieldExists, .fieldSigned, .fieldLshiftU64,
    .fieldRshiftU64, .typeIdLocal, .typeIdTarget, .typeExists, .typeSize,
    .enumvalExists, .enumvalValue, .typeMatches] : List CoreKind)[n]?

def FuncInfo.words (r : FuncInfo) : Words := [r.insnOff, r.typeId]
def LineInfo.words (r : LineInfo) : Words := [r.insnOff, r.fileNameOff, r.lineOff, r.lineCol]
def CoreRelo.words (r : CoreRelo) : Words := [r.insnOff, r.typeId, r.accessStrOff, r.kind.code]

def readFuncInfo : Reader Nat FuncInfo
  | o :: i :: ws => some (⟨o, i⟩, ws)
  | _ => none

def readLineInfo : Reader Nat LineInfo
  | o :: f :: l :: c :: ws => some (⟨o, f, l, c⟩, ws)
  | _ => none

def readCoreRelo : Reader Nat CoreRelo
  | o :: i :: a :: k :: ws => do return (⟨o, i, a, ← CoreKind.ofCode k⟩, ws)
  | _ => none

def SecInfo.words {α : Type} (put : α → Words) (s : SecInfo α) : Words :=
  s.secNameOff :: s.records.length :: s.records.flatMap put

def readSec {α : Type} (get : Reader Nat α) : Reader Nat (SecInfo α)
  | off :: count :: ws => do
    guard (count != 0)
    let (rs, tail) ← readMany get count ws
    return (⟨off, rs⟩, tail)
  | _ => none

def putSub {α : Type} (size : Nat) (put : α → Words) (ss : List (SecInfo α)) : Words :=
  if ss.isEmpty then [] else size :: ss.flatMap (SecInfo.words put)

def getSub {α : Type} (size : Nat) (get : Reader Nat α) : Words → Option (List (SecInfo α))
  | [] => some []
  | n :: ws => do
    guard (n == size && !ws.isEmpty)
    readAll (readSec get) ws.length ws

def Ext.funcWords (x : Ext) : Words := putSub 8 FuncInfo.words x.funcs
def Ext.lineWords (x : Ext) : Words := putSub 16 LineInfo.words x.lines
def Ext.reloWords (x : Ext) : Words := putSub 16 CoreRelo.words x.relos

def Ext.header (x : Ext) : Words :=
  let f := x.funcWords.length * 4
  let l := x.lineWords.length * 4
  [32, 0, f, f, l, f + l, x.reloWords.length * 4]

def populated {α : Type} (ss : List (SecInfo α)) : Bool :=
  ss.all fun s => !s.records.isEmpty

def Ext.wireFits (x : Ext) : Bool :=
  (populated x.funcs && populated x.lines && populated x.relos) &&
  (wordsFit x.header && wordsFit x.funcWords && wordsFit x.lineWords && wordsFit x.reloWords)

def encodeExt (e : Endian) (x : Ext) : Option Bytes := do
  guard x.wireFits
  return preamble e ++ putWords e x.header ++ putWords e x.funcWords ++
    putWords e x.lineWords ++ putWords e x.reloWords

/-- A zero-length subsection may also carry a zero offset. -/
def offsetFits (expected off len : Nat) : Bool :=
  off == expected || (len == 0 && off == 0)

def readExtBody (e : Endian) (f l c : Nat) (bs : Bytes) : Option Ext := do
  guard (f % 4 == 0 && l % 4 == 0 && c % 4 == 0)
  let (fs, rest) ← readMany (getWord e) (f / 4) bs
  let (ls, tail) ← readMany (getWord e) (l / 4) rest
  let (cs, []) ← readMany (getWord e) (c / 4) tail | none
  return ⟨← getSub 8 readFuncInfo fs, ← getSub 16 readLineInfo ls, ← getSub 16 readCoreRelo cs⟩

def readExtHeader (e : Endian) (bs : Bytes) : Option Ext := do
  let (len, _) ← getWord e bs
  match len with
  | 24 =>
    let ([_, 0, f, lo, l], body) ← readMany (getWord e) 5 bs | none
    guard (offsetFits f lo l)
    readExtBody e f l 0 body
  | 32 =>
    let ([_, 0, f, lo, l, co, c], body) ← readMany (getWord e) 7 bs | none
    guard (offsetFits f lo l && offsetFits (f + l) co c)
    readExtBody e f l c body
  | _ => none

def decodeExt (bs : Bytes) : Option (Endian × Ext) := do
  let (e, rest) ← getPreamble bs
  return (e, ← readExtHeader e rest)

end Silmaril.Machine.BPF.BTF
